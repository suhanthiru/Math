"""Variational exploration of weighted qutrit Fisher comparisons.
Differentiate after optimizing the real tangent. Real S allowed indefinite
in Hermitian coordinates for polynomial certificates. No clipping of a
negative branch of S. Reconstruct physical beta = S^2 only for PSD S.
"""
import numpy as np
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
from cqc import *
import argparse,json

def coords():
    out=[]
    for i in range(3):
        out.append(np.diag(ket(3,i)))
    for c in [1.,1j]:
        for i in range(3):
            t=np.outer(ket(3,i),ket(3,(i+1)%3))
            out.append((c*t+np.conj(c)*t.T)/np.sqrt(2.))
    return np.stack(out)
V=coords()
P=np.stack([proj(t) for t in [*np.eye(3),*fourier(3).T]])
# Maps S -> S o P_j
A=np.einsum('iab,jbc,kca->jik',V,P,V).real
def solve(v,w,full=False):
    scale=np.linalg.norm(v)
    x=v/scale
    D=A@x
    p=D@x
    if p.min()<1.e-15:return -.99,np.zeros_like(v)
    g=np.sqrt(np.array([w]*3+[1.]*3)/p)
    y=(D-p[:,None]*x)*g[:,None]
    l,U=np.linalg.eigh(y@y.T)
    h=U[:,-1]
    T=h@y/np.sqrt(l[-1])
    q=D@T
    grad=2*((g*h)@np.einsum('abc,c->ab',A,T)-((g*h*q)/p)@D)
    # Envelope theorem with multiplier for x.T = 0
    grad-=2*((g*h)@p)*T
    if full:
        S=x@V.reshape(9,-1)
        Y=T@V.reshape(9,-1)
        return dict(w=w,ratio=l[-1],Q=(q[:3]**2/p[:3]).sum(),R=(q[3:]**2/p[3:]).sum(),
               spec=np.linalg.eigvalsh(S.reshape(3,3)).tolist(),s=x.tolist(),y=T.tolist(),
               p=p.tolist(),d=(q/p).tolist())
    return -l[-1],-np.sqrt(l[-1])*(grad-x*(x@grad))/scale

def run(job):
    w,k=job
    rng=np.random.default_rng(k)
    v=rng.normal(size=9)
    if k%3==1:v[:3]+=3
    if k%3==2:
        W=unit([0.,1.,-1.])
        v=np.einsum('iab,ba->i',V,proj(W)).real+.08*v
    ans=minimize(solve,v,args=(w,),jac=True,method='BFGS',options={'maxiter':300,'gtol':2.e-10})
    return dict(seed=k,**solve(ans.x,w,True))

if __name__=='__main__':
    opt=argparse.ArgumentParser()
    opt.add_argument('--weights',nargs='+',type=float,default=[1.,.9,.75,.6,.5,.4,.3,.2,.1,.05,.02])
    opt.add_argument('--workers',type=int,default=4)
    opt.add_argument('--starts',type=int,default=48)
    opt.add_argument('--out',default='results/wy.jsonl')
    args=opt.parse_args()
    rng=np.random.default_rng(711)
    v,h=rng.normal(size=(2,9))
    e=1.e-5
    if abs((solve(v+h*e,.5)[0]-solve(v-h*e,.5)[0])/(2*e)-solve(v,.5)[1]@h)>1.e-7:
        raise RuntimeError('gradient')
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for w in args.weights:
            m=list(pool.map(run,[(w,31209+i) for i in range(args.starts)]))
            for r in m:print(json.dumps(r),file=f)
            f.flush()
            a=max(m,key=lambda r:r['ratio'])
            print(w,'max',round(a['ratio'],9),'q,r',np.round([a['Q'],a['R']],6),
                    'eigs',np.round(a['spec'],5),'p',np.round(a['p'],4),flush=True)
