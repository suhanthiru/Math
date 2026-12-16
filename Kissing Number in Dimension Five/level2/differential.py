"""Exploratory dual value and gradient with respect to all site inner products."""
from model import *
from atoms import grams
from numpy.polynomial import Polynomial

def edge_gradient(k,X,h):
    edges=list(combinations(range(k),2))
    val=np.zeros(len(X))
    g=np.zeros_like(X)
    if k<3:return val,g
    sign=2 if k==4 else 1
    def at(i,j):return edges.index((min(i,j),max(i,j)))
    dh=h.deriv()
    for m,(i,j) in enumerate(edges):
        a,b=[v for v in range(k) if v not in (i,j)] if k==4 else [3-i-j]*2
        r=at(i,a);s=at(j,a);u=at(i,b);v=at(j,b)
        t=X[:,m]; z=sign*h(t)
        L=X[:,r]-X[:,s];R=X[:,u]-X[:,v]
        val+=z*L*R
        g[:,m]+=sign*dh(t)*L*R
        g[:,r]+=z*R;g[:,s]-=z*R
        g[:,u]+=z*L;g[:,v]-=z*L
    return val,g
def simple(eta,coeff=(0,0,3,4)):
    return eta*Polynomial([1,-2])*Polynomial(coeff)**2

class Dual:
    def __init__(self,K,F,eta=0,h=None):
        self.K=K;self.F=F;self.eta=eta
        self.h=simple(eta) if h is None else h
        lib=ctypes.CDLL(str(BASE/'scratch/differential.dll'))
        lib.backprop.argtypes=[ctypes.c_size_t]*6+[ctypes.c_void_p]*7
        lib.backprop.restype=None
        self.lib=lib
        zero=(0,)*8
        memo={zero:0}
        for i in range(8):memo[tuple(int(i==j) for j in range(8))]=i+1
        dag=[]
        def slot(e):
            if e not in memo:
                i=int(np.argmax(e))
                u=list(e);u[i]-=1
                a=slot(tuple(u))
                memo[e]=9+len(dag)
                dag.append((i+1,a))
            return memo[e]
        pol=[]
        for i,(a,b) in enumerate(zip(K.po,K.po[1:])):
            for c,ind in K.mons[a:b]:
                p=slot(tuple(int(j) for j in ind%(K.d1+1)))
                pol.append((c,p,i))
        self.dag=np.asarray(dag,np.uint32)
        self.pol=np.array(pol,dtype=[('c','d'),('ind','u4'),('poly','u4')])
        off=[0];weights=[]
        for a,b in zip(K.eo,K.eo[1:]):
            tmp=[]
            for n,m,k,l,u,v,r,s,f in K.ent[a:b]:
                if F[n]==0:continue
                tmp.append((F[n]*f,k,u,v))
                if m:tmp.append((F[n]*f,l,r,s))
            weights.extend(sorted(tmp,key=lambda e:e[1:]))
            off.append(len(weights))
        self.off=np.asarray(off,np.uint32)
        self.weights=np.array(weights,dtype=[('c','d'),('id','u4'),('a','u2'),('b','u2')])
        assert self.weights.itemsize==self.pol.itemsize==16
        self.ids={2:[0],3:[0,1,3],4:list(range(6))}
    def batch(self,k,X):
        X=np.asarray(X,dtype=float,order='C')
        assert X.shape[1]==k*(k-1)//2 and 2<=k<=4
        G=self.K.grp[k]
        Y=np.empty((len(X),7))
        x=X
        if k<4:
            x=np.ones((len(X),6))
            x[:,self.ids[k]]=X
        self.lib.backprop(len(X),self.K.d2//2,len(G),len(self.dag),len(self.pol),len(self.K.po)-1,
                          *(p.ctypes.data for p in (x,G,self.dag,self.pol,self.off,self.weights,Y)))
        v=Y[:,0];g=Y[:,1:][:,self.ids[k]]
        if k>2:
            b,db=edge_gradient(k,X,self.h)
            v=v+b;g=g+db
        return v,g
    def eval(self,k,X,threads=2):
        if len(X)<192 or threads==1:return self.batch(k,X)
        with ThreadPoolExecutor(threads) as pool:
            vals=list(pool.map(lambda t:self.batch(k,t),np.array_split(X,threads)))
        return tuple(np.concatenate(a) for a in zip(*vals))

def check(K,F,eta):
    xs,w=published()
    du=Dual(K,F,eta)
    print('DAG',len(du.dag),'terms',len(du.pol))
    rng=np.random.default_rng(51346)
    for k in (2,3,4):
        X=xs[k-1]
        X=X[rng.choice(len(X),57,replace=False)]
        u,der=du.batch(k,X)
        truth=K.rows(k,X)@F[:K.n]+eta*local(k,X)
        err=abs(truth-u).max()
        h=rng.normal(size=X.shape);h=h/np.linalg.norm(h,axis=1,keepdims=True)
        dt=2e-6
        delta=(du.batch(k,X+h*dt)[0]-du.batch(k,X-h*dt)[0])/(2*dt)
        g=(der*h).sum(axis=1)
        print('k',k,'ranges',min(u),max(u),'max err',err,'derivative err',abs(delta-g).max(),'scale',abs(g).max())
        assert np.allclose(truth,u,atol=2.e-10,rtol=1.e-9)
        assert np.allclose(delta,g,atol=2.e-6,rtol=2.e-5)
    t=time.monotonic()
    p,q=du.eval(4,xs[-1][:1024])
    print('1024 rows',time.monotonic()-t)
if __name__=='__main__':
    name=sys.argv[1] if len(sys.argv)>1 else 'k1420'
    F=np.load(BASE/'scratch'/(name+'-state.npz'))['F']
    d1,d2=(8,10) if name=='k810' else (14,20)
    check(Kernel(d1,d2),F,F[-1]/100)
