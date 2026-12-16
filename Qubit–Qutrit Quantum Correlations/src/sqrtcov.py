from cqc import *
import json
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor

def matrices(v,n=3):
    S=gram(unpack(v,n))
    S=S/np.linalg.norm(S)
    U=fourier(n)
    H=S@U
    p=np.abs(H)**2
    a,b=p.sum(1),p.sum(0)
    C=p-np.outer(a,b)
    return C,a,b,np.abs(S)**2,np.abs(U.conj().T@H)**2

def coeff(v,n,weight):
    C,a,b,q,r=matrices(v,n)
    A=(1-weight)*np.diag(a)+weight*q
    B=(1-weight)*np.diag(b)+weight*r
    L=np.linalg.cholesky(A)
    R=np.linalg.cholesky(B)
    M=np.linalg.solve(R,np.linalg.solve(L,C).T)
    return np.linalg.svd(M,compute_uv=False)[0]

def run(job):
    n,w,i=job
    rng=np.random.default_rng(i)
    v=rng.normal(size=2*n*n)
    o=minimize(lambda v:-coeff(v,n,w),v,method='L-BFGS-B',options={'maxiter':180,'ftol':1e-13})
    m=gram(unpack(o.x,n))
    return dict(n=n,w=w,i=i,c=-float(o.fun),p=np.linalg.eigvalsh(m).tolist(),v=o.x.tolist())
if __name__=='__main__':
    with ProcessPoolExecutor(4) as ex,open('results/sqrtcov.jsonl','w') as f:
        for n,w in [(3,0.),(3,.333333333),(3,-.5),(3,-2.),(5,0.)]:
            vals=list(ex.map(run,[(n,w,1570+i) for i in range(28)]))
            for r in vals:print(json.dumps(r),file=f)
            f.flush()
            m=max(vals,key=lambda v:v['c'])
            print(n,w,m['c'],m['p'],flush=True)
