"""Search for obstructions to a sufficient normalized trace-exponential inequality.
An objective below zero is NOT by itself a CQC witness. Records the actual gaps."""
from cqc import *
from scipy.optimize import minimize
from scipy.special import logsumexp
import json, argparse

def lm(m):
    a,e=np.linalg.eigh(m)
    return (e*np.log(np.maximum(a,1.e-18)))@e.conj().T

def joint_excess(r,d=3):
    a,b=reduce(r)
    U=basis(2,d)
    H=np.kron(lm(a),np.eye(d,dtype=complex))+np.kron(I2,lm(b))
    for V,p in zip([np.eye(2*d),U],tables(r)):
        ll=np.log(p.clip(1.e-26)/np.outer(p.sum(1),p.sum(0)).clip(1.e-26))
        H+=(V*ll.ravel())@V.conj().T
    w,V=np.linalg.eigh(H)
    y=logsumexp(w)
    return y,(V*np.exp(w-y))@V.conj().T

def trial(v,d):
    # Bloch factors and unnormalized complex matrix, centered likelihoods
    v3=v[:3];r3=v3/np.hypot(1,np.linalg.norm(v3))
    a=bloch(*r3); b=gram(unpack(v[3:3+2*d*d],d)); t=v[3+2*d*d:].reshape(2,d)
    U=basis(2,d)
    H=np.kron(lm(a),np.eye(d,dtype=complex))+np.kron(I2,lm(b))
    pz,px=tables(np.kron(a,b))
    for j,(V,p) in enumerate(zip([np.eye(2*d),U],[pz,px])):
        m=p.sum(0); q=p.sum(1)
        tv=t[j]-np.dot(t[j],m)
        b1=max(1.,-tv.min()/q[0],tv.max()/q[1]); tv=tv/(b1+1.e-7)
        ll=np.log(1+np.outer([1/q[0],-1/q[1]],tv))
        H+=(V*ll.ravel())@V.conj().T
    w,V=np.linalg.eigh(H)
    y=logsumexp(w)
    return y,(V*np.exp(w-y))@V.conj().T,tv,r3,b

def run_one(job):
    d,seed=job
    rng=np.random.default_rng(seed)
    v=rng.normal(size=3+2*d*d+2*d)
    v[-2*d:]*=.1
    v[0]=rng.uniform(.1,.7);v[2]=rng.uniform(.1,.7);v[1]*=.1
    o=minimize(lambda u:-trial(u,d)[0],v,method='L-BFGS-B',
               options=dict(maxiter=300,maxfun=30000,ftol=4.e-14,gtol=5.e-9))
    y,r,t,al,b=trial(o.x,d)
    return dict(n=d,seed=seed,excess=float(y),input=o.x.tolist(),alpha=al.tolist(),
                beta=save_matrix(b),**info(r))

if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=3);p.add_argument('--num',type=int,default=32)
    args=p.parse_args()
    with ProcessPoolExecutor(4) as e, open(f'results/dual{args.n}.jsonl','w') as f:
        for r in e.map(run_one,[(args.n,35173+i) for i in range(args.num)]):
            print(json.dumps(r),file=f,flush=True)
            print(r['seed'],r['excess'],r['gap'],flush=True)
