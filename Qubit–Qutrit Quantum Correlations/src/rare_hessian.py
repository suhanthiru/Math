"""Challenge the rare-outcome inequality after radial differentiation.
Check first derivative, Hessian, and relaxed curvature of both crossed bounds.
These diagnostics are stronger than the claimed inequality."""
from cqc import *
from rare import settings,paulis,state
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
import json,argparse
def parts(y):
    # Four coefficients of each subnormalised 2x2 block
    return np.einsum('pij,...ji->...p',np.array([I2,X,Y,Z]),y).real
def lower(m,p):
    u=1-p
    s=p.clip(0,1.-2.e-12)
    t=np.sqrt(s.clip(1.e-14))
    if m=='weak':return 1+s/3
    if m=='mid':return 3/(3-s)
    return np.arctanh(t)/t

def compare(y,r,c,mode):
    pa=np.array([Z,X])
    e=np.array([z for J,z in settings(c)])
    B=np.array([proj(v) for v in e])
    B=np.stack((B,I2-B),axis=1)
    block=parts(np.einsum('bkji,minj->bkmn',B,y.reshape(2,2,2,2)))
    weights=block[:,:,0].clip(1.e-12);v=block[:,:,1:]/weights[:,:,None]
    a=np.array(r)
    # Bob states for the two Alice readouts
    C=parts(np.einsum('bnm,minj->bij',pa,y.reshape(2,2,2,2)))
    base=parts(np.trace(y.reshape(2,2,2,2),axis1=0,axis2=2))
    x=a[[2,0]]
    v3=v[:,:,[2,0]]
    D=C-x[:,None]*base
    Y0=(base[None,None,:]+np.array([1.,-1.])[None,:,None]*C[:,None,:])/2
    p=Y0[:,:,0].clip(1.e-12)
    h=Y0[:,:,1:]/p[:,:,None]
    h0=base[1:]
    def sq(a):return np.sum(a*a,axis=-1)
    def dot(a,b):return np.sum(a*b,axis=-1)
    def hess(a,b):
        rr=sq(a);u=dot(a,b)
        T=lower(mode,rr)
        return T*sq(b)+(1/(1-rr).clip(2.e-12)-T)*u*u/rr.clip(1.e-14)
    if mode=='first':
        def at(v):return np.arctanh(np.clip(v,-1+1.e-12,1-1.e-12))
        def th(v):return lower(mode,sq(v))[...,None]*v
        f=weights*dot(v-a,th(v)-th(a))
        b=weights[:,:,None]*(v3-x)*(at(v3)-at(x))
        E=(np.log(p.clip(1.e-15))+.5*np.log((1-sq(h)).clip(1.e-15)))
        E=E-np.log((1+np.array([1.,-1.])[None,:]*x[:,None])/2)
        Z0=np.sum((E[:,0]-E[:,1])*D[:,0]+dot(th(h[:,0])-th(h[:,1]),D[:,1:]))/2
    else:
        f=weights*hess(v,v-a)
        b=weights[:,:,None]*(v3-x)**2/(1-v3*v3).clip(2.e-12)
        d=D[:,None,1:]-h*D[:,None,:1]
        Z0=np.sum((D[:,None,0]**2+hess(h,d))/(4*p))
    j=b[0,0,0]+b[1,0,1]
    crossed=b[0,:,1].sum()+b[1,:,0].sum()
    return .5*(Z0+f.sum()-crossed)-j,j
def solve(job):
    seed,c,mode=job
    rng=np.random.default_rng(seed)
    m=4
    def parse(v):
        W=v[:-2].reshape(m,m)
        r=np.array([v[-2],0.,v[-1]])
        r=r/np.sqrt(1+r@r)
        return .99999999*gram(W)+.00000001*np.eye(4)/4,r
    def obj(v):
        y,a=parse(v)
        h,i=compare(y,a,c,mode)
        return h/(.04+i)
    if seed%2==0:
        a,b=rng.uniform(.02,.48,2)
        q,r=[proj(e) for J,e in settings(c)]
        y=np.kron(I2+a*X+b*Z,I2)
        for J,e in settings(c):y+=rng.uniform(-.33,.33)*np.kron(J,proj(e))
        ev,U=np.linalg.eigh(y.real)
        v=np.r_[(U*np.sqrt(ev.clip(.01))).ravel(),a,b]
    else:v=rng.normal(size=18)
    o=minimize(obj,v,method='L-BFGS-B',options=dict(maxiter=170,ftol=1.e-13))
    y,r=parse(o.x)
    scores={m:compare(y,r,c,m)[0] for m in ['weak','mid','full','first']}
    from rare_cross import objective
    A,B=objective(y,bloch(*r),c)
    return dict(mode=mode,seed=seed,c=c,opt=o.fun,**scores,excess=float(A[0]+B[0])/2,
                r=r.tolist(),state=save_matrix(y))
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--starts',type=int,default=10)
    a=p.parse_args()
    with ProcessPoolExecutor(a.workers) as pool,open('results/rare-hessian.jsonl','w') as f:
        for mode in ['full','first','mid']:
            for c in [1/3,.45]:
                out=list(pool.map(solve,[(61705+i,c,mode) for i in range(a.starts)]))
                for row in out:print(json.dumps(row),file=f,flush=True)
                w=min(out,key=lambda v:v['opt'])
                print({k:v for k,v in w.items() if k!='state'},flush=True)
if __name__=='__main__':main()
