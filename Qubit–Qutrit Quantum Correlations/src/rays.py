"""Two pure product rays: unrestricted phases, prescribed or variable local angles."""
import argparse, json
import numpy as np
from scipy.optimize import minimize
from scipy.special import entr
from concurrent.futures import ProcessPoolExecutor
from cqc import *

F=fourier(3)
def states(v,fix_a,fix_b):
    aa=unpack(v[:8],2)
    bb=unpack(v[8:],3)
    a,b=(ket(2),unit([1.,1.])) if fix_a else (unit(aa[:,0]),unit(aa[:,1]))
    u=unit(bb[:,0])
    w=unit(bb[:,1])
    if fix_b:
        w=unit(w-np.vdot(u,w)*u)
    return a,b,u,w

def gap(p,a,b,u,v):
    def t(x,y):
        return max(0.,1-abs(np.vdot(x,y))**2)
    def L(t):
        w=p*(1-p)*t
        small=2*w/(1+np.sqrt(max(0.,1-4*w)))
        return entr(small)+entr(1-small)
    A=t(a,b);B=t(u,v)
    quant=L(A)+L(B)-L(A+(1-A)*B)
    parts=[]
    for fa,fb in [(np.eye(2),np.eye(3)),(fourier(2),F)]:
        aa,ab=abs(fa.conj().T@a)**2,abs(fa.conj().T@b)**2
        ba,bb=abs(fb.conj().T@u)**2,abs(fb.conj().T@v)**2
        tab=p*np.outer(aa,ba)+(1-p)*np.outer(ab,bb)
        parts.append(entr(tab.sum(0)).sum()+entr(tab.sum(1)).sum()-entr(tab).sum())
    return quant-parts[0]-parts[1],quant,parts,A,B

def job(arg):
    p,fa,fb,seed=arg
    rng=np.random.default_rng(seed)
    def fun(v):
        a,b,u,w=states(v,fa,fb)
        g,t,(z,x),A,B=gap(p,a,b,u,w)
        xbar,zbar=(p*np.vdot(a,M@a).real+(1-p)*np.vdot(b,M@b).real for M in (X,Z))
        return (g/(p*(1-p)) + 4*max(0,.18-A)**2+4*max(0,.18-B)**2+
                8*max(0,.10-abs(xbar))**2+8*max(0,.10-abs(zbar))**2+
                8*max(0,.05-min(z,x)/(p*(1-p)))**2) if not fa else (
                g/(p*(1-p)) + 4*max(0,.22-B)**2 if not fb else g/(p*(1-p)))
    v=rng.normal(size=20)
    if seed%3==0:v[:8]=pack(np.stack([ket(2),unit([1.,1.])],axis=1))
    if seed%3==1:v[8:]=pack(np.stack([ket(3),unit([1.,1.,1.])],axis=1))
    out=minimize(fun,v,method='L-BFGS-B',options=dict(ftol=1.e-12,gtol=2.e-8,maxiter=250))
    a,b,u,w=states(out.x,fa,fb)
    r=two(p,a,b,u,w)
    g,t,(iq,ir),A,B=gap(p,a,b,u,w)
    ma,_=reduce(r)
    return dict(p=p,fixed_alice=fa,orthogonal_bob=fb,seed=seed,A=A,B=B,**info(r),
                reduction=g,x=np.trace(ma@X).real,z=np.trace(ma@Z).real,
                param=out.x.tolist(),success=bool(out.success))
if __name__=='__main__':
    pa=argparse.ArgumentParser()
    pa.add_argument('--starts',type=int,default=8)
    pa.add_argument('--workers',type=int,default=4)
    o=pa.parse_args()
    with ProcessPoolExecutor(o.workers) as e,open('results/rays.jsonl','w') as f:
        for i,(a,b) in enumerate([(True,True),(True,False),(False,True),(False,False)]):
            for j,p in enumerate([.5,.35,.2,.08,.01,.0001,.000001]):
                rows=list(e.map(job,[(p,a,b,813628+1000*i+50*j+k) for k in range(o.starts)]))
                for r in rows:print(json.dumps(r),file=f)
                f.flush()
                small=min(rows,key=lambda r:r['gap'])
                print(a,b,p,small['gap'],small['A'],small['B'],flush=True)
