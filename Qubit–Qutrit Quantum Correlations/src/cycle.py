"""Test a Golden--Thompson route. GT1, GT2 are upper bounds, not CQC gaps."""
import json
from concurrent.futures import ProcessPoolExecutor
from cqc import *
from scipy.optimize import minimize
from scipy.special import logsumexp
from dual import lm
from sandwich import randomv,factors

def mexp(A,ex=1.):
    w,v=np.linalg.eigh(A)
    return (v*np.exp(w[...,None,:]*ex))@v.conj().swapaxes(-1,-2)

def calc(a,b,d,e,idx=2):
    n=len(b)
    l,m=factors(a,b,d,e)
    U=mexp(lm(a)[None,:,:]+np.log(l).reshape(2,n).T[:,:,None]*I2,.5)
    Vf=fourier(n)
    V=mexp(lm(b)[None,:,:]+(Vf*np.log(m).reshape(2,1,n))@Vf.conj().T,.5)
    if idx==0:
        R=un(a,b,l,m)
        return np.array([calc(a,b,d,e,i) for i in [1,2]]+[R])
    Vx=fourier(2)
    A=(Vx.conj().T@U@Vx).transpose(1,2,0)
    # X basis on Alice and Q on Bob. M_{ij} = diag(A_{ij}) V_j.
    nmat=(A[:,:,:,None]*V[None,:,:,:]).transpose(0,2,1,3).reshape(2*n,2*n)
    if idx==2:return np.trace(nmat@nmat).real-1
    if idx==1:return np.vdot(nmat,nmat).real-1
    raise ValueError("supported indices: 0, 1, 2")
def un(a,b,l,m):
    U=basis(2,len(b))
    A=np.kron(lm(a),np.eye(len(b)))+np.diag(np.log(l))
    B=np.kron(I2,lm(b))+(U*np.log(m))@U.conj().T
    return np.expm1(logsumexp(np.linalg.eigvalsh(A+B)))

def seedv(seed,n,k):
    rng=np.random.default_rng(seed)
    v=rng.normal(size=3+2*n*k+2*n)
    v[:3]*=[.6,.1,.6];v[-2*n:]*=.14
    if seed%3==1:
        V=np.c_[ket(n),fourier(n)[:,0]]
        V=np.linalg.qr(V)[0]
        v[3:-2*n]=pack(np.c_[V,np.zeros((n,k-2))])
    return v
def one(job):
    seed,n,idx=job
    k=n # full rank
    v=seedv(seed,n,k)
    o=minimize(lambda v:-calc(*randomv(v,n),idx),v,method='L-BFGS-B',
               options={'ftol':1.e-14,'maxiter':200,'maxfun':7500})
    a,b,d,e=randomv(o.x,n)
    l,m=factors(a,b,d,e)
    return dict(seed=seed,n=n,idx=idx,score=float(-o.fun),values=[calc(a,b,d,e,i) for i in [1,2]]+[un(a,b,l,m)],v=o.x.tolist())
if __name__=='__main__':
    with ProcessPoolExecutor(4) as pool,open('results/cycle.jsonl','w') as f:
        for idx,number in [(1,6),(2,40)]:
            r=list(pool.map(one,[(28323+i,3,idx) for i in range(number)]))
            for x in r:print(json.dumps(x),file=f)
            print(idx,max(r,key=lambda v:v['score']),flush=True)
