"""Find a small two-dimensional example for the weakened interpolation test."""
import numpy as np
import json
import itertools,sys
from scipy.optimize import minimize
from fractions import Fraction as F
from pathlib import Path

def constraints(y,k):
    a=y[:8].reshape(4,2)
    xi=np.vstack(([1.,0.],[1.,0.]-1.5*np.cumsum(a[:3],axis=0)))
    dot=lambda v,w: np.sum(v*w,axis=-1)
    beta=k/(1-k)
    low=(dot(a,a)+beta*dot(xi-a,xi-a))/2
    u=dot(a,xi)-low
    d=a[:-1]-a[1:]
    t=1.5*a[:-1]
    pen=(dot(d,d)+beta*dot(t-d,t-d))/2
    df=y[8:11]-y[9:12]
    gamma=max((1-1.5*k)**3/((1-1.5*k)**3+1.5*(1+(1-1.5*k)+(1-1.5*k)**2)),1/8)
    return np.r_[y[8:12]-low,u-y[8:12],df-dot(t,a[1:])-pen,dot(t,a[:-1])-pen-df,
                  dot(a[-1],a[-1])-gamma**2]-y[-1]

def integer_search(z,k,span,maxD):
    # k=1/8, h=3/2: store f-values multiplied by 56.
    assert k==1/8
    dot=lambda u,v: np.sum(u*v,axis=-1)
    perturb=np.array(list(itertools.product(range(-span,span+1),repeat=8))).reshape(-1,4,2)
    for d in range(1,maxD):
        g=np.rint(d*z).astype('int64')+perturb
        g=g[dot(g[:,3],g[:,3])*17389**2>2197**2*d*d]
        if len(g)==0: continue
        X=np.zeros_like(g)
        X[:,1:]=-3*np.cumsum(g[:,:3],axis=1)
        X[:,:,0]+=2*d
        Y=X-2*g
        L=28*dot(g,g)+dot(Y,Y)
        U=28*dot(g,X)-L
        D=g[:,:3]-g[:,1:]
        T=g[:,:3]+2*g[:,1:]
        pen=28*dot(D,D)+dot(T,T)
        l=84*dot(g[:,:3],g[:,1:])+pen
        u=84*dot(g[:,:3],g[:,:3])-pen
        ok=((L<=U).all(axis=1))&((l<=u).all(axis=1))
        for i in reversed(range(3)):
            L[:,i]=np.maximum(L[:,i],L[:,i+1]+l[:,i])
            U[:,i]=np.minimum(U[:,i],U[:,i+1]+u[:,i])
            ok&=(L[:,i]<=U[:,i])
        if ok.any():
            j=np.flatnonzero(ok)[0]
            f=[L[j,0]]
            for i in range(3):
                f.append(max(f[-1]-u[j,i],L[j,i+1]))
                assert f[-1]<=min(f[-2]-l[j,i],U[j,i+1])
            print('Found',d,g[j].tolist(),list(map(int,f)),flush=True)
            return dict(x0=[d,0],gradients=g[j].tolist(),values_times_56=list(map(int,f)))

for r in json.loads(Path(sys.argv[1]).read_bytes()):
    if (r["h"],r["k"],r["mode"],r["co"])!=("3/2","1/8","local",False): continue
    w,v=np.linalg.eigh(r["gram"])
    A=v[:,-2:]*np.sqrt(w[-2:])
    a,b=A[0]
    A=A@np.array([[a,-b],[b,a]])/(a*a+b*b)
    y=np.r_[A[1:].ravel(),r["values"],0.]
    f=minimize(lambda t:-t[-1],y,method="SLSQP",constraints=[dict(type="ineq",fun=lambda t: constraints(t,1/8))],options={"ftol":1e-14,"maxiter":1500})
    print(A,f.success,f.fun,f.x,flush=True)
    Z=f.x[:8].reshape(4,2)
    for span,maxD in [(0,15000),(1,1500)]:
        print(integer_search(Z,1/8,span,maxD),flush=True)
