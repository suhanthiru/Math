"""Splitting off one logarithm in the normalized trace-exponential bound."""
from cqc import *
from scipy.optimize import minimize
from cycle import seedv,mexp
from sandwich import factors,randomv
from dual import lm
import json
def root(M):
    v,K=np.linalg.eigh(M)
    return (K*np.sqrt(v.clip(0)))@K.conj().T
def calc(a,b,d,e,idx):
    n=len(b);V=basis(2,n)
    l,m=factors(a,b,d,e)
    H=np.diag(np.log(l))+(V*np.log(m))@V.conj().T
    La=np.kron(lm(a),np.eye(n));Lb=np.kron(I2,lm(b))
    if idx=='ab':
        R=np.kron(root(a),root(b))
    elif idx=='b':
        R=np.kron(I2,root(b));H=H+La
    elif idx=='a':
        R=np.kron(root(a),np.eye(n));H=H+Lb
    W=R@mexp(H,.5)
    return np.trace(W@W).real-1
def run(job):
    seed,n,idx=job
    v=seedv(seed,n,2 if seed%2==0 and idx!='a' else n)
    o=minimize(lambda v:-calc(*randomv(v,n),idx),v,method='L-BFGS-B',
               options={'ftol':1.e-14,'maxiter':200,'maxfun':7500})
    return dict(seed=seed,n=n,idx=idx,score=float(-o.fun),v=o.x.tolist())

if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(4) as pool,open('results/split.jsonl','w') as f:
        for idx in ['ab','b','a']:
            r=list(pool.map(run,[(23710+i,3,idx) for i in range(32)]))
            for x in r:print(json.dumps(x),file=f)
            m=max(r,key=lambda h:h['score'])
            print(idx,m['score'],m['seed'],flush=True)
