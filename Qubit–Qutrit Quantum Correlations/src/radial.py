"""Probe monotonicity and convexity on the path from the product of marginals.
The path is normalized to end at rho. A negative slope or curvature is an
obstruction to a stronger bound, not a CQC violation.
"""
from cqc import *
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
import json
from flow import entropy_slope,classical_slope
def Tmap(r,x):
    a,b=reduce(r)
    c,d=reduce(x)
    return x-np.kron(c,b)-np.kron(a,d)
def Tadj(r,y):
    a,b=reduce(r)
    H=np.kron(I2,b)@y
    K=np.kron(a,np.eye(len(b)))@y
    z=y-np.kron(reduce(H)[0],np.eye(len(b)))-np.kron(I2,reduce(K)[1])
    return (z+z.conj().T)*.5

def slope(Y):
    n=len(Y)//2
    a,b=reduce(Y)
    V=Y-np.kron(a,b)
    u,g,d=entropy_slope(Y,V)
    for A in [np.eye(2*n),basis(2,n)]:
        project=lambda M:(A.conj().T@M@A).diagonal().real.reshape(2,n)
        w,h,j=classical_slope(project(Y),project(V))
        u-=w
        g-=(A*h.ravel())@A.conj().T
        d-=(A*j.ravel())@A.conj().T
    return u,d+Tadj(Y,g)

def curvature(Y):
    a,b=reduce(Y)
    V=Y-np.kron(a,b)
    n=len(b)
    _,_,d=entropy_slope(Y,V)
    u=np.vdot(V,d).real
    c,_=tables(Y)
    l,j=tables(V)
    for t,h in zip(tables(Y),[l,j]):u-=(h*h/t.clip(1.e-15)).sum()
    return float(u)
def cost(v,n):
    W=unpack(v,2*n)
    Y=gram(W)
    u,d=slope(Y)
    g=d@W
    m=np.vdot(W,W).real
    return float(u),pack((2/m)*(g-W*np.vdot(W,g).real/m))
def worker(job):
    seed,n=job
    rng=np.random.default_rng(seed)
    W=random_vec(rng,(2*n,2*n))
    V=np.c_[ket(n),fourier(n)[:,0]]
    U=np.kron(I2,np.linalg.qr(V)[0])
    if seed%3==0:W=U@(U.conj().T@W)+.04*W
    if seed%3==1:
        F=(2/n-1)*Z+2*np.sqrt(n-1)/n*X
        t=rng.uniform(.16,.68)
        A=(np.eye(4)+t*(np.kron(Z,Z)+np.kron(X,F))-t*t*np.kron(Y,Y))/4
        w,v=np.linalg.eigh(A)
        W=U@((v*np.sqrt(w.clip(.003)))@v.conj().T)@U.conj().T+.005*W
    o=minimize(cost,pack(unit(W)),args=(n,),jac=True,method='L-BFGS-B',options=dict(ftol=2.e-14,gtol=1.e-9,maxiter=450,maxcor=20))
    y=gram(unpack(o.x,2*n))
    a,b=reduce(y)
    return dict(seed=seed,n=n,score=float(o.fun),curvature=curvature(y),rho=save_matrix(y),
                alpha=[np.trace(a@op).real for op in (X,Y,Z)],**info(y))

if __name__=='__main__':
    with ProcessPoolExecutor(4) as pool,open('results/radial.jsonl','w') as f:
        for n,runs in [(3,72),(2,10),(4,8),(5,8)]:
            vals=list(pool.map(worker,[(85103+i,n) for i in range(runs)]))
            for d in vals:print(json.dumps(d),file=f,flush=True)
            b=min(vals,key=lambda d:d['score'])
            print({k:v for k,v in b.items() if k!='rho'},flush=True)
