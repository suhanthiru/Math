"""Probe homogeneous even coherence moments on a two-dimensional support.
Bob is maximally mixed, one Alice coefficient diagonal on Bob in the F basis.
c=cos of the angle between the two Bob Bloch axes. Integrate by Gauss-Legendre.
"""
import numpy as np
from scipy.optimize import minimize
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
import argparse,json

@lru_cache(None)
def nodes(m):
    x,w=np.polynomial.legendre.leggauss(m)
    return (x+1.)/2,w/2
def eval_m(x,u,z,v,w,k,p,c,N=80):
    # X-block W has diagonal z +/- v and skew-free and skew off-diagonals w +/- k.
    # Bob direction for the Z readout c Z + sqrt(1-c^2) X.
    r,l=nodes(N)
    l=l*(p-1)*r**(p-2)
    den1=1-(r*(x+u))**2;den2=1-(r*(x-u))**2
    g=(z+v)**2/den1+(z-v)**2/den2+(w+k)**2/((1+r*u)**2-(r*x)**2)+(w-k)**2/((1-r*u)**2-(r*x)**2)
    h=(z*z-v*v-w*w+k*k)**2/(den1*den2)
    a0=2;a1=g
    for _ in range(1,p//2):
        a0,a1=a1,g*a1-h*a0
    j=z**p*(1-(r*x)**2)**(-p//2)
    y=c*v+np.sqrt(1-c*c)*w
    a=l@(a1*.5-j)
    b=((z+y)**p+(z-y)**p)/2-z**p
    return a-b,a,b
def cost(v,p,c,aligned):
    x,u,h,w,k=v
    x,u=np.tanh(x),np.tanh(u)
    x,u=(x+u)/2,(x-u)/2
    z,y=np.cos(h),np.sin(h)
    d=np.sqrt(1.-c*c)
    if aligned:w=0.
    f=c*y+d*w;j=d*y-c*w
    a,b,g=eval_m(x,u,z,f,j,k,p,c)
    return a/(1.+abs(b)+g)
def run(job):
    p,c,i,aligned=job
    rng=np.random.default_rng(i)
    v=rng.normal(size=5);v[2:]*=[1.,.2,.04]
    if i%3==1:v[:2]*=.3
    if i%3==2:v[2]*=.05
    o=minimize(cost,v,args=(p,c,aligned),method='L-BFGS-B',
               bounds=[(-2.,2.)]*2+[(-6.,6.)]+[(-2.,2.)]*2,options=dict(ftol=1.e-14,maxiter=135))
    return dict(seed=i,p=p,c=c,aligned=aligned,score=o.fun,x=o.x.tolist())
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--starts',type=int,default=28)
    a.add_argument('--workers',type=int,default=4)
    a.add_argument('--out',default='results/moments.jsonl')
    args=a.parse_args()
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for c in [-1/3,0.,-.5,-.52]:
            for al in (True,False):
                for p in [2,4,6,8,12]:
                    r=list(pool.map(run,[(p,c,55330+i,al) for i in range(args.starts)]))
                    m=min(r,key=lambda y:y['score'])
                    print(c,al,p,m['score'],m['x'],flush=True)
                    for y in r:print(json.dumps(y),file=f,flush=True)
