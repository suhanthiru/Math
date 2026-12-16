"""Repair a nearly consistent assignment by growing one SAT subproblem."""
from sparsewalk import *
from collections import deque
from functools import lru_cache

class Patch:
    def __init__(self,P,S,C,E,V,backend='g4'):
        self.P=P
        self.S=S
        self.C=C
        self.E=E
        self.old=V
        self.s=Solver(name=backend)
        self.s.add_clause([1]);self.k=1
        self.shell={}
        self.free={}
        self.hints=[]
        a,b,d=E.T
        both=np.vstack([E,E[:,[1,0,2]]])
        perm=np.argsort(both[:,0],kind='stable')
        self.nb=both[perm,1:]
        self.off=np.cumsum(np.r_[0,np.bincount(both[:,0],minlength=len(C))])
        self.lbl=lru_cache(maxsize=250000)(lambda i:int.from_bytes(P[i].tobytes(),'little'))
        assert np.all((V>=S)&(V<S+C))
        self.bad=np.concatenate([self.errors(F) for F in np.array_split(E,25)])

    def errors(self,F):
        a,b,d=F.T
        return F[np.bitwise_count(self.P[self.old[a]]^self.P[self.old[b]]).sum(1)>d]

    def grow(self,x):
        if x in self.free or self.C[x]==1:return
        old=int(self.old[x]);c=int(self.C[x]);lo=int(self.S[x])
        L=list(range(lo,lo+c))
        if x in self.shell:v=self.shell.pop(x)
        else:self.k+=1;v=self.k
        self.hints.append(v)
        if c==2:V=[v,-v] if lo==old else [-v,v]
        else:
            V=list(range(self.k+1,self.k+1+c));self.k+=c
            V[old-lo]=v
            self.s.add_clause(V)
            if c<=6:self.s.append_formula([[-u,-t] for h,u in enumerate(V) for t in V[:h]])
            else:
                enc=CardEnc.atmost(V,1,top_id=self.k,encoding=EncType.seqcounter)
                self.s.append_formula(enc.clauses);self.k=enc.nv
        W=[self.lbl(i) for i in L]
        self.free[x]=W,V
        for y,d in self.nb[self.off[x]:self.off[x+1]].tolist():
            if y in self.free:
                Z,U=self.free[y]
                L0,H0,R1,G1=(W,V,Z,U) if len(W)<=len(Z) else (Z,U,W,V)
                a=list(zip(R1,G1))
                clauses=[]
                for z,u in zip(L0,H0):
                    D=[w for q,w in a if (z^q).bit_count()<=d]
                    if len(D)!=len(a):clauses.append([-u]+D)
                if clauses:self.s.append_formula(clauses)
            else:
                w=self.lbl(int(self.old[y]))
                bad=[u for z,u in zip(W,V) if (z^w).bit_count()>d]
                if not bad:continue
                if self.C[y]==1:g=1
                else:
                    if y not in self.shell:self.k+=1;self.shell[y]=self.k
                    g=self.shell[y]
                self.s.append_formula([[-g,-u] for u in bad])
    def solve(self,seconds=190,start='all',cap=35000):
        t=time.monotonic()
        if not len(self.bad):return self.old
        for x,y,d in self.bad.tolist():
            self.grow(x);self.grow(y)
        nadd=0
        for j in range(15000):
            if len(self.free)>cap or time.monotonic()-t>seconds:return
            if j%30==0 or j<4:
                print('sat',j,'size',len(self.free),len(self.shell),self.k,'added',nadd,'time',round(time.monotonic()-t,2),flush=True)
            self.s.set_phases(self.hints);self.hints=[]
            self.s.conf_budget(100000)
            r=self.s.solve_limited(assumptions=list(self.shell.values()))
            if r is None:return
            if r:
                model=self.s.get_model()
                out=self.old.copy()
                for x,(W,V) in self.free.items():out[x]=self.S[x]+next(i for i,z in enumerate(V) if model[abs(z)-1]==z)
                print('SAT',len(self.free),int((out!=self.old).sum()),'sec',round(time.monotonic()-t,2),flush=True)
                return out
            core=set(self.s.get_core() or [])
            if not core:
                print('no solution in this list restriction',flush=True);return False
            extra=[x for x,g in self.shell.items() if g in core]
            assert extra
            nadd=len(extra)
            for x in extra:self.grow(x)
        return
    def __del__(self):self.s.delete()
def go(row=2,file='tmp/focused2.npy'):
    with np.load(f'tmp/seedlist_{row}.npz') as f:P,S,C,E=f['P'],f['S'],f['C'],f['E']
    v=np.load(file)
    g=Patch(P,S,C,E,v)
    print('bad',len(g.bad),flush=True)
    z=g.solve()
    if z is not None and z is not False:
        q,X,Y,_=load_row(row);n,L,R=terms(q)
        save(row,q,X,decode(P[z],R),E)
        print('checked',row,flush=True)
if __name__=='__main__':go()
