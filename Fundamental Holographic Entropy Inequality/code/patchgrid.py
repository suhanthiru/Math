"""Small dynamic SAT repairs around remaining bad edges. Search only."""
from gridsolve import *
from boxcheck import choice
from seeds import folded
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from functools import lru_cache

class GridSAT:
    def __init__(self,n,L,R,X,E,V,step,radius=2,backend='g4',precheck=True):
        self.step=step;self.X=X;self.E=E;self.r=radius
        self.L=L;self.R=R;self.n=n;self.t=time.monotonic()
        keys=grid_id(X,L)
        self.D={int(k):i for i,k in enumerate(keys)}
        self.keys=keys
        self.delta=np.cumprod([1]+[a+1 for m,a in L][:-1]).tolist()
        P=packed(R,V)[:,0]
        A,B,H=E.T
        self.bad=E[np.bitwise_count(P[A]^P[B])>H]
        self.V=V
        self.Y=output_labels(R)
        self.P=packed(R,self.Y)[:,0].tolist()
        by={z:i for i,z in enumerate(self.P)}
        self.old=[by[z] for z in P.tolist()]
        self.M=sets(n,R,self.Y)
        self.pins=set(np.searchsorted(keys,grid_id(np.asarray(pins(n,L),np.uint8),L)).tolist())
        self.m=len(self.Y)
        self.all=(1<<self.m)-1
        self.dist=lru_cache(maxsize=21000)(lambda x,d:sum(1<<j for j,h in enumerate(self.P) if (self.P[x]^h).bit_count()<=d))
        self.par=[sum(1<<j for j,z in enumerate(self.P) if z.bit_count()%2==c) for c in (0,1)]
        self.bound=lru_cache(maxsize=60000)(self._bound)
        self.s=Solver(name=backend)
        self.s.add_clause([1]);self.k=1
        self.free={};self.shell={};self.hints=[]
        self.pre=precheck
        self.domains=lru_cache(maxsize=40000)(self._domain)
        self.union=lru_cache(maxsize=20000)(self._union)
        print('bad',len(self.bad),'radius',self.r,'init',round(time.monotonic()-self.t,2),flush=True)
    def nb(self,i):
        x=self.X[i].tolist();k=int(self.keys[i])
        for j,u in enumerate(x):
            w=self.step[j]
            if u:
                a=self.D.get(k-w*self.delta[j])
                if a is not None:yield a,w
            if u<self.L[j][1]:
                a=self.D.get(k+w*self.delta[j])
                if a is not None:yield a,w
    def _bound(self,i):
        z=self.old[i]
        if i in self.pins:return 1<<z
        x=self.X[i].tolist()
        a=sum(x);weights=[a]*(self.n+1)
        for j,(m,b) in enumerate(self.L):
            for t in bits(m):weights[t]+=b-2*x[j]
        p=self.par[a%2]
        for t,w in enumerate(weights):p&=self.M[t][min(w,len(self.M[t])-1)]
        p&=self.dist(z,self.r)
        return p | (1<<z)
    def _union(self,p,d):
        k=0
        for z in bits(p):k|=self.dist(z,d)
        return k
    def _domain(self,i):
        p=self.bound(i)
        if self.pre:
            for j,d in self.nb(i):
                b=self.bound(j)
                if b.bit_count()<=8:p&=self.union(b,d)
        return p|(1<<self.old[i])
    def grow(self,x):
        if x in self.free or x in self.pins:return
        if x in self.shell:v=self.shell.pop(x)
        else:self.k+=1;v=self.k
        self.hints.append(v)
        old=self.old[x]
        P=self.domains(x);c=P.bit_count()
        if c==1:
            self.s.add_clause([v]);self.free[x]=(P,{old:v})
        elif c==2:
            m=next(bits(P^(1<<old)));self.free[x]=(P,{old:v,m:-v})
        else:
            Q={old:v}
            for z in bits(P^(1<<old)):self.k+=1;Q[z]=self.k
            ids=list(Q.values());self.s.add_clause(ids)
            if c<=6:self.s.append_formula([[-u,-w] for h,u in enumerate(ids) for w in ids[:h]])
            else:
                enc=CardEnc.atmost(ids,1,top_id=self.k,encoding=EncType.seqcounter)
                self.s.append_formula(enc.clauses);self.k=enc.nv
            self.free[x]=P,Q
        _,Q=self.free[x]
        for j,d in self.nb(x):
            if j in self.free:
                H,U=self.free[j]
                A,C,B=(Q,H,U) if c<=len(U) else (U,P,Q)
                clauses=[]
                for z,u in A.items():
                    b=self.dist(z,d)&C
                    if b!=C:clauses.append([-u]+[B[t] for t in bits(b)])
                if clauses:self.s.append_formula(clauses)
            else:
                bad=P&~self.dist(self.old[j],d)
                if not bad:continue
                if j in self.pins:g=1
                else:
                    if j not in self.shell:self.k+=1;self.shell[j]=self.k
                    g=self.shell[j]
                self.s.append_formula([[-g,-Q[z]] for z in bits(bad)])
    def solve(self,limit=150,cap=18000):
        for x,y,d in self.bad.tolist():
            self.grow(x);self.grow(y)
        for j in range(2500):
            tm=time.monotonic()-self.t
            if j%40==0 or j<5:print('iter',j,len(self.free),len(self.shell),self.k,round(tm,2),flush=True)
            if len(self.free)>cap or tm>limit:break
            self.s.set_phases(self.hints);self.hints=[]
            self.s.conf_budget(25000)
            ok=self.s.solve_limited(assumptions=list(self.shell.values()))
            if ok is None:break
            if ok:
                model=self.s.get_model();out=self.V.copy()
                for i,(P,Q) in self.free.items():
                    z=next(z for z,u in Q.items() if model[abs(u)-1]==u)
                    out[i]=self.Y[z]
                A,B,H=self.E.T
                P=packed(self.R,out)
                for b in range(0,len(A),32768):
                    i=slice(b,b+32768)
                    assert (np.bitwise_count(P[A[i]]^P[B[i]]).sum(1)<=H[i]).all()
                print('solved',len(self.free),int((self.V!=out).any(1).sum()),round(time.monotonic()-self.t,2),flush=True)
                return out
            core=set(self.s.get_core() or ())
            if not core:
                print('restricted conflict',len(self.free),'s',round(time.monotonic()-self.t,2),flush=True)
                break
            for i in [k for k,w in self.shell.items() if w in core]:self.grow(i)
    def close(self):
        self.s.delete()
        self.union.cache_clear();self.bound.cache_clear();self.domains.cache_clear();self.dist.cache_clear()
def run(tag):
    q=hipvec('F7');n,L,R=terms(q)
    step,groups=choice(q,tag)
    X,E=box(L,step,groups)
    V=np.load(f'tmp/count_{tag}.npy').astype(np.int16)
    V=folded(V,R).astype(np.uint8)
    for r in (2,4):
        s=GridSAT(n,L,R,X,E,V,step,r)
        z=s.solve(150,12000);s.close()
        if z is not None:
            np.savez(f'tmp/grid_{tag}.npz',X=X,Z=z,k=1,q=q,steps=step,groups=groups)
            print('success',tag,flush=True)
            return True
        del s
if __name__=='__main__':
    for tag in sys.argv[1:]:
        if not Path(f'tmp/grid_{tag}.npz').exists():run(tag)
