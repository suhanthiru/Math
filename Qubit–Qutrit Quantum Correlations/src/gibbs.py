"""Search the 15-real-parameter Gibbs reduction and its radial derivative.
The slope is tested only as a stronger proposal. Raw gap is evaluated separately.
"""
import argparse,json
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.optimize import minimize
from cqc import *
from search import likelihood,logm_pos
from flow import classical_slope
from radial import Tadj

@lru_cache(None)
def design(n):
    """Basis of traceless local terms and the 2(n-1) measured interactions."""
    F=fourier(n)
    d=[]
    for j in range(1,n):
        t=np.arange(n)
        d.append(np.diag(((t<j)-j*(t==j))/np.sqrt(j*(j+1)/2)))
    b=d.copy()
    for i in range(n):
        for j in range(i):
            z=np.outer(ket(n,i),ket(n,j))
            b.extend([z+z.T,1j*(z-z.T)])
    return np.array([np.kron(q,np.eye(n)) for q in [X,Y,Z]]
        +[np.kron(I2,q) for q in b]+[np.kron(Z,q) for q in d]
        +[np.kron(X,F@q@F.conj().T) for q in d])

def gibbs(t,n):
    P=design(n)
    H=np.einsum('i,ijk->jk',t,P)
    w,U=np.linalg.eigh(H)
    e=np.exp(w-w[-1]);e/=e.sum()
    rho=(U*e)@U.conj().T
    d=w[:,None]-w
    L=np.divide(e[:,None]-e,d,out=(e[:,None]+e)*.5,where=abs(d)>1.e-6)
    def grad(g):
        B=U.conj().T@g@U
        B=B-np.eye(2*n)*np.dot(B.diagonal(),e)
        D=U@(B*L)@U.conj().T
        return np.einsum('ijk,kj->i',P,D).real
    return rho,H,grad

def cost(v,n,mode='slope',flags=()):
    y,H,grad=gibbs(v,n)
    a,b=reduce(y)
    V=y-np.kron(a,b)
    mul=np.zeros_like(v)
    if mode=='slope':
        s=np.vdot(H,V).real;G=np.zeros_like(y);F=H.copy()
        mul=np.einsum('ijk,kj->i',design(n),V).real
    elif mode=='gap':
        A,sa=logm_pos(a);B,sb=logm_pos(b)
        G=H-np.kron(A,np.eye(n))-np.kron(I2,B)
        s=sa+sb+np.linalg.eigvalsh(y)@np.log(np.linalg.eigvalsh(y).clip(1e-30))
    for O,M in zip([np.eye(2*n),basis(2,n)],[Z,X]):
        m=(O.conj().T@y@O).diagonal().real.reshape(2,n)
        g,w=likelihood(m)
        if mode=='slope':
            A=(O.conj().T@V@O).diagonal().real.reshape(2,n)
            u,h,d=classical_slope(m,A)
            s-=u;G-=(O*d.ravel())@O.conj().T;F-=(O*h.ravel())@O.conj().T
        else:
            s-=w;G-=(O*g.ravel())@O.conj().T
        if flags:
            target,bias=flags
            if w<target:
                s+=40*(w-target)**2
                G+=80*(w-target)*(O*g.ravel())@O.conj().T
            z=np.trace(a@M).real
            if abs(z)<bias:
                s+=3*(abs(z)-bias)**2
                G+=6*(abs(z)-bias)*np.sign(z)*np.kron(M,np.eye(n))
    if mode=='slope':G+=Tadj(y,F)
    return float(s),grad(G)+mul

def trial(job):
    seed,n,mode,it=job
    rng=np.random.default_rng(seed)
    t=rng.normal(size=len(design(n)))
    t[:3]*=[.4,.1,.4];t[3:]*=rng.uniform(.1,1.5)
    if seed%3==1:
        A=np.eye(n)-proj(ket(n))-proj(unit([0]+[1]*(n-1)))
        L=np.kron(I2,A)
        add=-np.einsum('ijk,kj->i',design(n),L).real
        t+=add*(3 if seed%2 else 10)
    flags=[(),(.001,.07),(.012,.2),(.05,.32),(.003,.03)][seed%5]
    o=minimize(cost,t,args=(n,mode,flags),jac=True,method='L-BFGS-B',bounds=[(-16.,16.)]*len(t),
         options=dict(ftol=1.e-14,gtol=5.e-10,maxiter=it,maxcor=22))
    y,H,g0=gibbs(o.x,n)
    a,b=reduce(y)
    return dict(seed=seed,n=n,v=o.x.tolist(),mode=mode,flags=flags,steps=int(o.nit),success=bool(o.success),
        score=float(o.fun),slope=float(cost(o.x,n,'slope')[0]),**info(y),
        alpha=[np.trace(a@op).real for op in [X,Y,Z]],
        spectrum=np.linalg.eigvalsh(b).tolist(),rho=save_matrix(y))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=60)
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--steps',type=int,default=550)
    p.add_argument('--out',default='results/gibbs.jsonl')
    opt=p.parse_args()
    rng=np.random.default_rng(86)
    for n in [2,3,4]:
        y=rng.normal(size=len(design(n)));v=rng.normal(size=len(y))
        for m in ['slope','gap']:
            a,g=cost(y,n,m,(.1,.3))
            h=1.e-5;d=(cost(y+h*v,n,m,(.1,.3))[0]-cost(y-h*v,n,m,(.1,.3))[0])/(2*h)
            if abs(d-g@v)>2.e-6:raise ArithmeticError((n,m,d,g@v))
    with ProcessPoolExecutor(opt.workers) as pool,open(opt.out,'w') as f:
        for n,m,N in [(3,'slope',opt.starts),(3,'gap',opt.starts),(2,'slope',16),(4,'slope',12),(5,'gap',12)]:
            v=list(pool.map(trial,[(47152+i,n,m,opt.steps) for i in range(N)]))
            for d in v:print(json.dumps(d),file=f,flush=True)
            b=min(v,key=lambda z:z[m]);e=min(v,key=lambda z:z['gap'])
            print(n,m,b['seed'],b['slope'],b['gap'],b['alpha'],'min gap',e['gap'],e['seed'],flush=True)
