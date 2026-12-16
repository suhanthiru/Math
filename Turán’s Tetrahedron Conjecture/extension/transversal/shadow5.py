"""Five slots in the shadow ratio problem. Solve small relaxed moment systems.
This program is for numerical discovery only. No output is used as a proof."""
from shadowflags import *
from collections import Counter,defaultdict
from pathlib import Path
import sys, time
sys.path.insert(0,str(Path('../../.deps').resolve()))
import numpy as np
from scipy import sparse
import clarabel as cb
start=time.time()
def log(*a):print('%.2f'%(time.time()-start),*a,flush=True)
def gbit(g,i,j):return g[max(i,j)*(max(i,j)-1)//2+min(i,j)]
def hbit(h,i,j,k):
    a,b,c=sorted((i,j,k))
    return h[c*(c-1)*(c-2)//6+b*(b-1)//2+a]
def a3(g,h):return g[:3]+h[:1]
def a4(g,h):return g[:6]+h[:4]
@cache
def connected(g,h):
    # Every sampled vertex costs finite mass (dimension-free bound)
    # if it lies in a G-edge or misses an H edge completed from a G edge.
    # A single absent G vertex may be integrated first.
    n={3:3,6:4,10:5}[len(g)]
    for i in range(n):
        if any(gbit(g,i,k) for k in range(n) if k!=i):continue
        if not any(y and i not in t and not hbit(h,i,*t) for t,y in zip(colex(n,2),g)):return False
    return True
def moment(g,h,k,wide):
    # x_k records counts of incident G-edges, absent extensions for G pairs,
    # and present extensions of unmarked pairs, relative to three roots.
    g1=g[k*(k-1)//2:][:3]
    h1=h[1 if k==3 else 4:][:3]
    v=g1+tuple(h1[j]^g[j] for j in range(3))
    if wide:
        f=sum(x<<i for i,x in enumerate(v))
        return (f,) if f else ()
    return tuple(i+1 for i,x in enumerate(v) if x)
class Five:
    def __init__(self,wide=False):
        self.wide=wide
        self.data=[]
        self.build()
    def build(self):
        T=valid()
        keys={k:k for k in ()}
        num=Counter()
        self.types={}
        for n in (3,4):
            for u,P in basis(n):
                for g,h in P:self.types[g+h]=u
        for n in (3,4,5):
            for a,P in (data(5) if n==5 else basis(n)):
                if not connected(*P[0]):continue
                eq=Counter();b=Counter();c=Counter();g3=Counter()
                weight=1/factorial(n)
                def add(pool,k,v=1):
                    if v:pool[k]+=v
                if n==3:
                    add(eq,('project',a),-6)
                for g,h in P:
                    s=a3(g,h)
                    if n==3:
                        add(c,('stat',s))
                        add(c,('deg',s))
                        if g[0]:
                            add(c,('miss',s))
                            # local Hessian: half the degree difference squared
                            add(c,('hess',s))
                        # conditional 3x3 CND on zero sum space
                        x=2*g[0] + 2*g[1] - g[2]
                        for i,j in ((0,0),(0,1),(1,1)):
                            add(c,('metric',s,i,j),[2*g[0],g[0]+g[1]-g[2],2*g[1]][i+j])
                        add(g3,(s,0,0))
                    if n==4:
                        if connected(g[:3],h[:1]):
                            add(b,('stat',s),g[3])
                            add(b,('deg',s),-g[3])
                            if g[0]:
                                add(b,('miss',s),-2*(1-h[1]))
                                add(b,('hess',s),-2*(1-h[1]))
                            z=[(h[j+1]-g[j]) for j in range(3)]
                            for i,j in ((0,0),(0,1),(1,1)):
                                add(b,('metric',s,i,j),2*[2*z[0],z[0]+z[1]-z[2],2*z[1]][i+j])
                            for j in moment(g,h,3,self.wide):
                                add(g3,(s,0,j));add(g3,(s,j,0))
                        k=a4(g,h)
                        add(c,('deg4',k))
                        if g[0]:add(c,('miss4',k))
                    if n==5:
                        if g[9] and connected(g[:3],h[:1]):add(eq,('project',self.types[s]))
                        if connected(g[:3],h[:1]):
                            # h for root 0 and two final slots 3,4 uses bit h[7].
                            add(b,('stat5',s),-(g[3]+g[6]+g[9]-h[7]))
                            if g[0]:
                                add(c,('hess',s),-(g[3]-g[4])*(g[6]-g[7])/2)
                            for i in moment(g,h,3,self.wide):
                                for j in moment(g,h,4,self.wide):
                                    add(g3,(s,i,j))
                        if connected(g[:6],h[:4]):
                            k=a4(g,h)
                            add(b,('deg4',k),-g[6])
                            if g[0]:add(b,('miss4',k),-2*(1-h[4]))
                self.data.append((n,a,weight,eq,b,c,g3))
                num[n]+=1
            log(n,num[n])
        self.byid={(n,a):i for i,(n,a,*_) in enumerate(self.data)}
    def setup(self,q,tag=''):
        # q is 3 times a proposed lower bound. All rows use nonnegative expectation.
        T,Y=systems(Q(str(q)))
        n=len(self.data)
        idx=[self.byid.get((k,a)) for k,a,t in T]
        def expand(x):
            v=np.zeros(n)
            for i,z in zip(idx,x):
                if i is None:assert z==0
                else:v[i]=float(z)
            return v
        e,d,A,K=zip(*Y)
        e=expand(e);d=expand(d)
        ineq=[expand(x) for x in zip(*A)]
        def sym(Z):
            r=len(Z);return sparse.vstack([sparse.csr_matrix(Z[i][j])*(1 if i==j else np.sqrt(2.)) for j in range(r) for i in range(j+1)])
        K=[(z[0],[[z[1][i][j] for j in (0,2,4,5)] for i in (0,2,4,5)]) for z in K]
        blocks=[[[expand(b) for b in zip(*a)] for a in zip(*G)] for G in zip(*K)]
        eq=defaultdict(Counter);plus=defaultdict(Counter)
        allgs=defaultdict(set)
        def put(v,i,x):
            if x:v[i]+=x
        gm=defaultdict(Counter)
        for i,(k,_,u,E,B,C,D) in enumerate(self.data):
            for f,v in E.items():put(eq[f],i,u*v)
            for f,v in B.items():
                if f[0]=='stat5':put(plus[('stat',f[1])],i,u*v)
                elif f[0]=='stat':put(plus[f],i,u*v*q)
                else:put(plus[f],i,u*v)
            for f,v in C.items():
                if f[0]!='stat':put(plus[f],i,u*v*q)
            for f,v in D.items():
                t,a,b=f
                if v:
                    allgs[t]|={a,b}
                    put(gm[f],i,u*v)
        def tovec(m):
            ii=list(m)
            return sparse.csr_matrix((list(m.values()),([0]*len(ii),ii)),shape=(1,n),dtype=float)
        def stack(L):
            return sparse.vstack([tovec(v) for v in L])
        rays=set()
        if 'l' not in tag:
            for t in allgs:
                if t not in self.types:continue
                v=sorted(allgs[t])
                if t==self.types[t]:
                    # s is labelled; one ordering for each type suffices.
                    blocks.append([[tovec(gm[t,i,j]) for j in v] for i in v])
                    for i,j in product(v,repeat=2):
                        assert max([abs(x) for x in (gm[t,i,j].copy()-gm[t,j,i]).values()]+[0])<1.e-10
        if 'm' not in tag:
            for t in allgs:
                if t==self.types[t]:blocks.append([[tovec(plus['metric',t,min(i,j),max(i,j)]) for j in (0,1)] for i in (0,1)])
        F=[v for k,v in plus.items() if k[0][:6]!='metric' and (k[0][-1]!='4' or '4' in tag)]
        A=sparse.vstack([sparse.csr_matrix(np.stack(ineq)),stack(F)])
        E=sparse.vstack([sparse.csr_matrix(e),stack(eq.values())])
        UU=[E,-sparse.eye(n),-A]+[-sym(b) for b in blocks]
        c=[cb.ZeroConeT(E.shape[0]),cb.NonnegativeConeT(n),cb.NonnegativeConeT(A.shape[0])]+[cb.PSDTriangleConeT(len(b)) for b in blocks]
        U=sparse.vstack(UU,format='csc')
        rhs=np.zeros(U.shape[0]);rhs[0]=1
        return U,rhs,c,d
    def solve(self,q,tag='',dump=False):
        U,rhs,c,d=self.setup(q,tag)
        log('size',U.shape,U.nnz)
        opt=cb.DefaultSettings()
        opt.max_threads=2;opt.verbose=False
        opt.tol_gap_abs=opt.tol_gap_rel=opt.tol_feas=2.e-8
        s=cb.DefaultSolver(sparse.csc_matrix((len(d),len(d))),d,U,rhs,c,opt).solve()
        log('relax',q/3,s.status,s.obj_val,s.obj_val_dual)
        if dump:
            for (k,t,*_),v in zip(self.data,s.x):
                if v>1.e-4 and k<5:print(k,''.join(map(str,t)),round(v,7))
            np.savez('shadow5sol.npz',x=s.x,z=s.z,c=float(q))
if __name__=='__main__':
    opts=sys.argv[1] if len(sys.argv)>1 else ''
    import pickle
    file=Path('five-'+('wide' if 'w' in opts else 'small')+'.pkl')
    if not file.is_file():
        X=Five(wide='w' in opts)
        with file.open('wb') as stream:pickle.dump(X,stream)
    else:
        with file.open('rb') as stream:X=pickle.load(stream)
    for q in (sys.argv[2:] or ('0.58','0.6','0.63','2/3')):
        X.solve(float(Q(q)*3),opts,'d' in opts)
