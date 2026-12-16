"""Vary the normalized likelihood factors, testing a multivariate GT upper bound.
Positive bound excess is an obstruction to a route, not to CQC."""
from cqc import *
from scipy.optimize import minimize
import json
def factors(a,b,d,e,joint=True):
    n=len(b)
    U=basis(2,n)
    p,t=tables(np.kron(a,b))
    def vec(v,p):
        q=p.sum(1)
        m=p.sum(0)
        if joint:v=v-v@m
        v=v/(max(1.,-v.min()/q[0],v.max()/q[1])+1.e-7)
        return (1+np.outer([1/q[0],-1/q[1]],v)).ravel()
    return vec(d,p),vec(e,t)
def calc(a,b,d,e,rot=True,joint=True):
    l,m=factors(a,b,d,e,joint)
    da,A=np.linalg.eigh(a);db,B=np.linalg.eigh(b)
    lam=np.kron(da.clip(0),db.clip(0))
    U=np.kron(A,B)
    V=basis(2,len(b)).conj().T@U
    P=(U.conj().T*np.sqrt(l))@U
    Q=(V.conj().T*np.sqrt(m))@V
    g=lam**.25
    if not rot:
        T=(P*g)@(Q*g)
        return (T*T.T).sum().real-1
    gg=np.outer(g,g)
    L=np.log(gg.clip(1.e-200))
    diff=L[:,:,None,None]-L[None,None,:,:]
    w=np.divide(diff,np.sinh(diff),out=np.ones_like(diff),where=np.abs(diff)>1.e-7)
    T=P*g;S=Q*g
    return np.einsum('ij,jk,kl,li,ikjl->',T,S,T,S,w).real-1

def randomv(v,d):
    r=v[:3]/np.hypot(1.,np.linalg.norm(v[:3]))
    a=bloch(*r);b=gram(unpack(v[3:-2*d],d))
    return a,b,v[-2*d:-d],v[-d:]

def one(job):
    seed,n,rot=job
    rng=np.random.default_rng(seed)
    k=n if seed%2 else 2
    v=rng.normal(size=3+2*n*k+2*n)
    v[:3]*=[.6,.1,.6];v[-2*n:]*=.14
    if seed%3==1:
        V=np.c_[ket(n),fourier(n)[:,0]]
        V=np.linalg.qr(V)[0]
        v[3:-2*n]=pack(np.c_[V,np.zeros((n,k-2))])
    o=minimize(lambda v:-calc(*randomv(v,n),rot),v,method='L-BFGS-B',
               options={'ftol':1.e-14,'maxiter':180,'maxfun':7500})
    return dict(seed=seed,n=n,rot=rot,score=float(-o.fun),v=o.x.tolist())

if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(4) as pool,open('results/sandwich.jsonl','w') as f:
        for opt in [True,False]:
            r=list(pool.map(one,[(48210+i,3,opt) for i in range(24)]))
            for x in r:print(json.dumps(x),file=f)
            print(opt,max(r,key=lambda h:h['score']),flush=True)
