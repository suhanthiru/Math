"""Product-state test in the dual space. No inverse tiny eigenvalues.
Search is purely diagnostic. A singular anchor means a supported limit.
"""
from cqc import *
import numpy as np
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import json, argparse

@lru_cache(None)
def readout(n):
    return np.array([proj(u) for u in np.eye(n)]+[proj(u) for u in fourier(n).T])

def susceptibility(a,b,wy=False,details=False):
    n=b.shape[0]
    P=readout(n)
    z,x=(np.trace(a@C).real for C in [Z,X])
    m=np.einsum('ijk,kj->i',P,b).real
    obs=np.repeat([(Z-z*I2)/np.sqrt(1-z*z),(X-x*I2)/np.sqrt(1-x*x)],n,axis=0)
    B=(P-m[:,None,None]*np.eye(n))/np.sqrt(np.maximum(m,1.e-29))[:,None,None]
    Q=(obs[:,:,None,:,None]*B[:,None,:,None,:]).reshape(2*n,2*n,2*n)
    da,A=np.linalg.eigh(a)
    db,V=np.linalg.eigh(b)
    U=np.kron(A,V)
    e=np.kron(da,db).clip(0)
    if wy:
        L=(e[:,None]+e+4*np.sqrt(np.outer(e,e)))/6
    else:
        l=np.log(np.maximum(e,1.e-300))
        diff=l[:,None]-l
        L=np.divide(e[:,None]-e,diff,out=(e[:,None]+e)/2,where=abs(diff)>1.e-7)
        L[np.outer(e,e)==0]=0.
    q=(U.conj().T@Q@U).reshape(2*n,-1)
    K=((q*L.ravel())@q.conj().T).real
    if not details:
        return np.linalg.eigvalsh(K)[-1]
    mu,v=np.linalg.eigh(K)
    W=(v[:,-1]@q).reshape(2*n,2*n)
    delta=U@(W*L)@U.conj().T
    return mu,delta

def anchor(v,n):
    # unitarily spectral parameterization with continuous factor weights
    x,y,z=v[:3]/np.hypot(np.linalg.norm(v[:3]),1.)
    return bloch(x,y,z),gram(unpack(v[3:],n))

def one(job):
    n,i,mode=job
    rng=np.random.default_rng(i)
    x=rng.uniform(.1,.85);z=rng.uniform(.1,.85)
    a=np.array([x,rng.uniform(-.5,.5),z])
    k=[2,3,n][i%3]
    b=random_vec(rng,(n,k))*np.exp(rng.uniform(-3.,0.,size=k))
    if i%4==0:
        b[:,0]=ket(n)
        b[:,1]=fourier(n)[:,0]
        b[:,2:]*=.05
    v=np.concatenate((a,pack(b/np.linalg.norm(b))))
    def obj(v):
        al,be=anchor(v,n)
        x,z=(np.trace(al@C).real for C in [X,Z])
        if x*x+z*z>1-1.e-10:return 100.
        value=1-susceptibility(al,be,wy=mode=='WY')
        return value/(x*x*z*z+1.e-4)+2*max(0,.08-abs(x))**2+2*max(0,.08-abs(z))**2
    o=minimize(obj,v,method='L-BFGS-B',options={'maxiter':220,'ftol':1.e-12,'gtol':1.e-8})
    aa,bb=anchor(o.x,n)
    mu,ds=susceptibility(aa,bb,details=True)
    return dict(n=n,mode=mode,rank_cap=k,seed=i,cost=float(o.fun),x=float(2*aa[0,1].real),
                y=float(-2*aa[0,1].imag),z=float(2*aa[0,0].real-1),
                km=mu[-1],wy=susceptibility(aa,bb,wy=True),spectrum=np.linalg.eigvalsh(bb).tolist(),
                beta=save_matrix(bb),vector=o.x.tolist())

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=24)
    p.add_argument('--workers',type=int,default=3)
    p.add_argument('--n',type=int,default=3)
    args=p.parse_args()
    with ProcessPoolExecutor(args.workers) as ex,open(f'results/anchors{args.n}.jsonl','w') as f:
        for mode in ['KM','WY']:
            for v in ex.map(one,[(args.n,i+91350,mode) for i in range(args.starts)]):
                print(json.dumps(v),file=f,flush=True)
                print(mode,v['seed'],v['km'],v['wy'],v['cost'],flush=True)
if __name__=='__main__':main()
