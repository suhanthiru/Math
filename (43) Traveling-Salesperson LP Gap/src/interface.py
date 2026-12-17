"""An exact phase-I simplex for a conditional law at a degree-three vertex.
Pure Python, deterministic. Does not read any precomputed solutions.
Explicitly use --control for the small calibration set. All masks use low bits first.
"""
import argparse,hashlib,json,math,os,time
from pathlib import Path

def need(b,*d):
    if not b:raise ArithmeticError(d)
def bits(m):
    while m:
        x=m&-m
        yield x.bit_length()-1
        m-=x

def portlaw(d,star,mode):
    # denominator of p is 3d. Law of the pair opposite i is p_j+p_k-p_i over 6d.
    if mode=='clip':p=[min(3*w,2*d) for v,w in star]
    elif mode=='thin':p=[2*w for v,w in star]
    elif mode=='flat':p=[min(4*w,2*d) for v,w in star]
    else:raise ValueError(mode)
    probs=[6*d-sum(p)]+[sum(p)-2*x for x in p]
    need(min(probs)>=0)
    return probs

class Oracle:
    def __init__(self,r,v,mode):
        self.d=d=r['den']
        self.v=v
        self.edges=E=[e for e in r['x'] if v not in e[:2]]
        self.star=S=[(a^b^v,w) for a,b,w in r['x'] if v in (a,b)]
        need(len(S)==3)
        self.quota=portlaw(d,S,mode)
        self.n=n=r['n']
        self.m=m=len(E)
        self.b=[8*w for a,b,w in E]+self.quota
        adj=[[] for _ in range(n)]
        for i,(a,b,w) in enumerate(E):
            adj[a].append((b,i))
            adj[b].append((a,i))
        a=S[0][0]
        path={a:0};todo=[a];masks=[0];tree=set()
        for a in todo:
            for b,i in adj[a]:
                if b in path:continue
                path[b]=path[a]^(1<<i)
                tree.add(i);todo.append(b)
        need(len(path)==n-1)
        for i,(a,b,w) in enumerate(E):
            if i not in tree:
                mask=path[a]^path[b]^(1<<i)
                masks+=[h^mask for h in masks]
        self.base=base=[0]+[path[S[(j+1)%3][0]]^path[S[(j+2)%3][0]] for j in range(3)]
        self.U=sum(1<<i for i,(a,b,w) in enumerate(E) if w==d)
        self.masks=masks
    def price(self,c,target):
        # Need only a strictly improving column. Every internal parity set is
        # F=base xor cycle. Forced load before connecting is 1_U + 1_(U xor F).
        E=self.edges
        m=self.m
        order=sorted(range(m),key=c.__getitem__)
        unit_cost=sum(c[i] for i in bits(self.U))
        best=target-unit_cost
        if best<=0:return None
        pattern=None
        tables=[]
        for i in range(0,m,8):
            tab=[0]
            for w in c[i:min(i+8,m)]:tab.extend(x+w for x in tab[:])
            tables.append(tab)
        while len(tables)<4:tables.append([0])
        a,b,g,h=tables[:4]
        def value(x):
            s=a[x&255]+b[(x>>8)&255]+g[(x>>16)&255]+h[(x>>24)&255]
            j=4;x>>=32
            while x:
                s+=tables[j][x&255];j+=1;x>>=8
            return s
        for tag,t in enumerate(self.quota):
            if t==0:continue
            lo=c[m+tag]
            if lo>=best:continue
            z=self.base[tag]^self.U
            for cycle in self.masks:
                x=z^cycle
                cost=lo+value(x)
                if cost>=best:continue
                f=x^self.U
                j=self.U&x
                groups=list(range(self.n))
                def root(v):
                    while groups[v]!=v:v=groups[v]
                    return v
                left=self.n-2
                for i in bits(f|j):
                    u,w,_=E[i];u=root(u);w=root(w)
                    if u!=w:groups[u]=w;left-=1
                if left:
                    for i in order:
                        u,w,_=E[i];u=root(u);w=root(w)
                        if u!=w:
                            cost+=2*c[i]
                            if cost>=best:break
                            groups[u]=w
                            left-=1
                            j|=1<<i
                            if not left:break
                if cost<best:
                    need(left==0)
                    pattern=(tag,f,j)
                    best=cost
                    if best==lo:break
            if best==0:break
        if pattern is None:return None
        tag,f,j=pattern
        return pattern,[m+tag,*bits(f),*bits(j),*bits(j)]
    def solve(self):
        # H is determinant times the inverse basis with H*b appended.
        # Lexicographic perturbation of b supplies an exact anti-cycling rule.
        b=self.b;l=len(b);H=[[int(i==j) for j in range(l)]+[b[i]] for i in range(l)]
        D=1;bas=[None]*l;piv=0
        while True:
            primal=[i for i in range(l) if bas[i]!=None]
            f=sum(H[i][-1] for i in primal)
            need(f<=6*self.d*D)
            if f==6*self.d*D:
                law=[[H[i][-1],*bas[i]] for i in primal if H[i][-1]]
                g=math.gcd(D,*(z[0] for z in law))
                return dict(v=self.v,piv=piv,scale=D//g,law=[[w//g,*u] for w,*u in law])
            c=[sum(H[i][j] for i in primal) for j in range(l)]
            if min(c)<0:
                col=[c.index(min(c))];label=None
            else:
                item=self.price(c,D)
                if item is None:
                    g=math.gcd(D,*c)
                    return dict(v=self.v,piv=piv,scale=D//g,dual=[x//g for x in c])
                label,col=item
            u=[sum(row[j] for j in col) for row in H]
            p=None
            for i,x in enumerate(u):
                if x<=0:continue
                if p is None:p=i;continue
                for j in range(-1,l):
                    diff=H[i][j]*u[p]-H[p][j]*x
                    if diff<0:p=i
                    if diff:break
            need(p is not None)
            old=H[p];d=u[p]
            for i,x in enumerate(u):
                if i==p:continue
                if x!=0:H[i]=[(d*r-x*t)//D for r,t in zip(H[i],old)]
                elif d!=D:H[i]=[d*r//D for r in H[i]]
                need(H[i][-1]>=0)
            D=d;bas[p]=label;piv+=1
            need(piv<20000)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--control',action='store_true')
    ap.add_argument('--mode',choices=['clip','flat','thin'],default='clip')
    ap.add_argument('--parts',type=int,default=1)
    ap.add_argument('--part',type=int,default=0)
    ap.add_argument('--out',type=Path,default=Path('cert/interface'))
    arg=ap.parse_args()
    key='control' if arg.control else 'test'
    src=Path('data/interface/'+key+'.jsonl').read_bytes()
    digest=hashlib.sha256(src).hexdigest()
    programs=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    lines=src.splitlines()
    need(0<=arg.part<arg.parts<=len(lines))
    arg.out.mkdir(exist_ok=True,parents=True)
    filename=arg.out/f'{key}-{arg.mode}-{arg.part:03d}of{arg.parts:03d}.jsonl'
    tag=[digest,programs,arg.mode,arg.part,arg.parts]
    def run():
        start=time.perf_counter();cases=0;negative=0
        # A completed file is immutable. Rerun only a failed shard.
        need(not filename.exists(),'Already present, run check_interface.py',str(filename))
        temp=filename.with_suffix(f'.{os.getpid()}.part')
        with temp.open('xb') as w:
            w.write((json.dumps(tag)+'\n').encode('ascii'))
            for i in range(arg.part,len(lines),arg.parts):
                p=json.loads(lines[i]);rows=[]
                for v in p['ports']:
                    sol=Oracle(p,v,arg.mode).solve()
                    cases+=1
                    if 'dual' in sol:
                        negative+=1
                        if negative<=4:print('OBSTRUCTION',i,p['id'],v,flush=True)
                    rows.append(sol)
                w.write((json.dumps([i,p['id'],rows],separators=(',',':'))+'\n').encode('ascii'))
                w.flush()
                print('POINT',i,p['id'],len(rows),sum(r['piv'] for r in rows),round(time.perf_counter()-start,3),flush=True)
        need(not filename.exists());temp.rename(filename)
        print('SOLVED',filename,cases,'of which obstructed',negative,'sha256',hashlib.sha256(filename.read_bytes()).hexdigest(),flush=True)
    run()
if __name__=='__main__':main()
