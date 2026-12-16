"""Shrink finite contradictions for the centered subproblem."""
from mono import *
import random,sys

def overlap(x,y):return sum(min(i,j) for i,j in zip(x,y))

class Instance:
    def __init__(self,X,C,near=100,comparable=False,solver='g4'):
        self.X=X
        self.s=s=Solver(name=solver)
        k=len(X)
        rows=[]
        for i,x in enumerate(X):
            ids=list(range(k+1,k+1+len(C[x])))
            k+=len(ids)
            rows.append(list(zip([mask(y) for y in C[x]],ids)))
            s.add_clause([-i-1]+ids)
            if len(ids)>1:
                enc=CardEnc.atmost(lits=ids,bound=1,encoding=EncType.seqcounter,top_id=k)
                s.append_formula(enc.clauses);k=enc.nv
        for i,x in enumerate(X):
            rx=sum(x)
            for j in range(i):
                y=X[j]; ry=sum(y)
                need=overlap(x,y)
                if need==0 or rx+ry-2*need>near or comparable and need<min(rx,ry):continue
                a,b=(i,j) if len(rows[i])<len(rows[j]) else (j,i)
                for z,p in rows[a]:
                    vs=[q for w,q in rows[b] if (z&w).bit_count()>=need]
                    if len(vs)<len(rows[b]):s.add_clause([-p,-b-1]+vs)

    def shrink(self,start=None,seed=0):
        s=self.s
        cur=set(start or range(1,1+len(self.X)))
        rng=random.Random(seed)
        order=list(cur)
        rng.shuffle(order)
        if s.solve(assumptions=order):return None
        cur=set(s.get_core())
        rng.shuffle(order)
        for v in order:
            if v in cur:
                Q=list(cur-{v})
                rng.shuffle(Q)
                if not s.solve(assumptions=Q):
                    cur=set(s.get_core())
        return cur

    def many(self,n):
        best=None
        for seed in range(n):
            Q=self.shrink(seed=seed)
            if Q is None:return
            if best is None or len(Q)<len(best):
                best=Q
                print(seed,len(Q),flush=True)
        return [self.X[j-1] for j in sorted(best)]

    def __del__(self):
        if hasattr(self,'s'):self.s.delete()

def main():
    t=time.monotonic()
    Y=list(it.product(*(range(b+1) for b in BETA)))
    C=limits(unary(range(7))[0],Y)
    for split in [(0,1,2),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]:
        A=unary(split)[0]
        print(split,len(A),sum(len(C[x]) for x in A),'time',time.monotonic()-t,flush=True)
        for near,comparable,n in [(2,True,3),(20,True,8),(20,False,12)]:
            B=Instance(A,C,near,comparable).many(n)
            print('size',len(B or []),'avg labels',sum(len(C[x]) for x in B or [])//max(len(B or []),1),'time',time.monotonic()-t,flush=True)
            if B is None:break
            A=B
        Path('tmp/shrink'+''.join(map(str,split))+'.json').write_text(json.dumps(A))
        print('inputs', [''.join(map(str,x)) for x in A],flush=True)
if __name__=='__main__':main()
