"""Compare the full X loss rather than the merged X loss.
A qubit-only test for reducing a split column by a rotated conjugation.
Negative numbers refer to the proposed comparison, not the CQC gap.
Inputs are three conditional Bloch vectors in x,z,y coordinates.
"""
import numpy as np
from scipy.optimize import minimize,minimize_scalar
import contextlib
from concurrent.futures import ProcessPoolExecutor
import argparse,json
from coherence_relax import ff,T

def values(V,p,angles):
    p=np.array([p,(1-p)*.5,(1-p)*.5])
    one=V[0]
    two=(V[1]+V[2])*.5
    dif=(V[1]-V[2])*.5
    avg=p@V
    # Full Holevo minus Z
    J=p@ff((V**2).sum(1))-ff(avg@avg)-p@ff(V[:,1]**2)+ff(avg[1]**2)
    Jx=p@ff(V[:,0]**2)-ff(avg[0]**2)
    Jm=p[0]*ff(one[0]**2)+(1.-p[0])*ff(two[0]**2)-ff(avg[0]**2)
    n=np.array([np.cos(angles),np.sin(angles)])
    def h(w,t=0.):
        z=(w[1:]@n)**2
        return ff(w[0]**2+z+t**2)-ff(z)
    s=dif[2]*n[0]-dif[1]*n[1]
    target=p[0]*h(one)+(1.-p[0])*h(two,s)-h(avg)
    return J-target,J-Jx,J-Jm

def out0(v):
    p=1./(1+np.exp(-v[0]))
    w=v[1:].reshape(3,3)
    return w/np.sqrt(1.+(w*w).sum(1,keepdims=True)),p
phase=np.linspace(-np.pi/2,np.pi/2,40,endpoint=False)
def eval0(v,model,detail=False):
    V,p=out0(v)
    # Include the angle parallel to the pair difference
    t=np.arctan2(V[1,2]-V[2,2],V[1,1]-V[2,1])
    ax=np.r_[phase,t]
    a,b,c=values(V,p,ax)
    if model=="zero":
        i=20;r=a[i];th=0.
    else:
        i=a.argmax()
        def cost(t):return -values(V,p,t)[0]
        g=minimize_scalar(cost,bounds=(ax[i]-.08,ax[i]+.08),method="bounded",options={"xatol":1.e-8})
        r=-g.fun;th=g.x
    if detail:return dict(ang=th,rot=r,xloss=b,merged=c,zero=a[20],parallel=a[-1],
                        p=p,V=V.tolist(),v=v.tolist(),score=max(r,b))
    return max(r,b)
def inv(V,p):
    return np.r_[np.log(p/(1-p)),(V/np.sqrt(1-(V*V).sum(1,keepdims=True))).ravel()]
def probe(job):
    k,mode=job
    rng=np.random.default_rng(83912+k)
    v=rng.normal(size=10)
    if k%3!=2:
        d=rng.uniform(-.15,.15,3)
        v0=np.array([.75,.32,.08])
        if k%3==0:
            d=np.array([.03,.16,-.015])
        a=rng.uniform(.06,.32,2)
        V=np.array([[a[0],.94,.08],v0+d,v0-d])
        V=V/np.maximum(1.,np.linalg.norm(V,axis=1,keepdims=True)*1.015)
        v=inv(V,rng.uniform(.05,.6))
    m=minimize(eval0,v,args=(mode,),method='L-BFGS-B',
               bounds=[(-7,7)]+[(-10,10)]*9,options={"ftol":1.e-13,"gtol":1.e-9,"maxiter":180})
    g=eval0(m.x,"rot",True)
    return dict(i=k,mode=mode,val=m.fun,**g)
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--workers",type=int,default=3)
    p.add_argument("--starts",type=int,default=24)
    p.add_argument("--out",default="results/axis-full.jsonl")
    a=p.parse_args()
    scope=ProcessPoolExecutor(a.workers) if a.workers>1 else contextlib.nullcontext(None)
    with scope as pool,open(a.out,"w") as f:
        execute=pool.map if pool else map
        for mode in ("zero","rot"):
            vals=list(execute(probe,[(i,mode) for i in range(a.starts)]))
            for v in vals:print(json.dumps(v),file=f,flush=True)
            print(mode,min(r['val'] for r in vals),min(vals,key=lambda r:r['score']),flush=True)
