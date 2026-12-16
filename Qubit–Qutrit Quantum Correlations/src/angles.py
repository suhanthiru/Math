"""Optimize the auxiliary crossed measurements on a general effective 2x2 plane.

The two tests in the problem still use fixed axes. This probes one possible
analytical proof and does not minimize CQC itself.
"""
from cqc import *
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import argparse,json
sig=np.array([I2,Z,X,Y])
obs=np.array([[np.kron(M,P) for P in sig] for M in sig])
def blo(Y):
    return np.einsum('abij,ji->ab',obs,Y).real
def lift(f):
    return np.einsum('ab,abij->ij',f,obs)
def make(t):
    if len(t)==16:W=t.reshape(4,4)
    else:W=unpack(t,4)
    r=gram(W);n=np.vdot(W,W).real
    def grad(M):
        g=lift(M)@W
        f=2*(g-W*np.vdot(W,g).real/n)/n
        return f.real.ravel() if len(t)==16 else pack(f)
    return r,blo(r),grad

def dirs(t,p=0):
    return np.stack([np.cos(t)*np.cos(p),np.sin(t)*np.cos(p),
                     np.sin(p)+0.*np.sin(t)],axis=-1)
def ddirs(t,p):
    return (np.stack([-np.sin(t)*np.cos(p),np.cos(t)*np.cos(p),0*t],axis=-1),
            np.stack([-np.cos(t)*np.sin(p),-np.sin(t)*np.sin(p),np.cos(p)+0*t],axis=-1))

def dot(x,y):return (x*y).sum(axis=-1)
def dy(x,y):return x[...,None]*y[...,None,:]
def ent(x):
    a=np.log((1+x).clip(1.e-18)/2);b=np.log((1-x).clip(1.e-18)/2)
    return -((1+x)*a+(1-x)*b)*.5,(b-a)*.5
def lens(x):
    n=np.linalg.norm(x,axis=-1)
    h,g=ent(n)
    return h,(g/n.clip(1.e-18))[...,None]*x
def chi(a,b,C,n):
    # Difference S(b) - sum_{+/-} w S( (b +/- C^t n)/(2w) ).
    # gradient w.r.t. a,b,C,n, in that order.
    w=n@a; z=n@C
    v,B=lens(b)
    A=np.zeros_like(n);D=np.zeros_like(z)
    for i in [1,-1]:
        p=(1+i*w).clip(1.e-15)
        y=(b+i*z)/p[...,None]
        h,g=lens(y)
        v=v-p*h/2
        A=A-(i*.5*(h-dot(g,y)))[...,None]*n
        B=B-.5*g
        D=D-i*.5*g
    gradn=dot(n,A)[...,None]*a+D@C.T
    return v,A,B,dy(n,D),gradn
def joint(a,b,C,n,m):
    x=n@a;y=m@b;z=dot(n@C,m)
    v,u=ent(x)
    v2,w=ent(y)
    t=0
    v=v+v2
    for i,j in [(1,1),(-1,1),(1,-1),(-1,-1)]:
        p=(1+i*x+j*y+i*j*z)/4
        l=np.log(p.clip(1.e-19))
        v=v+p*l
        u=u+.25*i*l
        w=w+.25*j*l
        t=t+.25*i*j*l
    return (v,u[...,None]*n,w[...,None]*m,t[...,None,None]*dy(n,m),
            u[...,None]*a+t[...,None]*(m@C.T),w[...,None]*b+t[...,None]*(n@C))
def vec(A,B,D):
    R=np.zeros(A.shape[:-1]+(4,4))
    R[...,1:,0]=A;R[...,0,1:]=B;R[...,1:,1:]=D
    return R
def blocks(y):
    return y[1:,0],y[0,1:],y[1:,1:]
def aux(y,p):
    nn=np.asarray(p);u,v=nn[:2]
    if len(nn)==4:f,g=nn[2:]
    else:f=g=0.*u
    n=dirs(u,f);m=dirs(v,g)
    a,b,C=blocks(y)
    w,A,B,D,h=chi(a,b,C,n)
    q,F,E,L,k=chi(b,a,C.T,m)
    s,G,J,V,d1,d2=joint(a,b,C,n,m)
    du,df=ddirs(u,f);dv,dg=ddirs(v,g)
    return (w+q-s, vec(A+E-G,B+F-J,D+L.swapaxes(-1,-2)-V),
            np.array([dot(h-d1,du),dot(k-d2,dv),dot(h-d1,df),dot(k-d2,dg)])[:len(nn)])
def target(y,b,mi=0.,bias=0.):
    a,d,C=blocks(y)
    val=0.;L=np.zeros_like(y)
    penalty=0.;M=np.zeros_like(y)
    for i in (1,-1):
        n=dirs(i*np.pi/4);m=dirs(i*np.arccos(b))
        h,U,V,D,_,_=joint(a,d,C,n,m)
        H=vec(U,V,D)
        val+=h;L+=H
        if mi>h:
            penalty+=50*(mi-h)**2;M+=100*(h-mi)*H
        r=a@n
        if bias>abs(r):
            penalty+=2*(bias-abs(r))**2;M[1:,0]+=4*(abs(r)-bias)*np.sign(r)*n
    return val,L,penalty,M
@lru_cache(None)
def grid(b,k):
    n,m=np.meshgrid(np.arange(k)*np.pi/k,np.arange(k)*np.pi/k)
    return np.array([np.r_[n.ravel(),-np.pi/4,np.pi/4],np.r_[m.ravel(),np.arccos(b),-np.arccos(b)]])
def worst(x,P,b,temp,mi=0.,bias=0.):
    r,y,grad=make(x)
    h,G,pen,M=target(y,b,mi,bias)
    v,E,_=aux(y,P)
    p=np.exp((v-v.max())*temp)
    val=v.max()+np.log(p.sum())/temp-h+pen
    D=np.einsum('i,ijk->jk',p/p.sum(),E)-G+M
    return val,grad(D)
def best(y,b,k=14,full=True,starts=4):
    P=grid(b,k)
    V=aux(y,P)[0]
    ix=np.argsort(-V)[:starts]
    top=V[ix[0]]
    d=P[:,ix[0]]
    if full:d=np.r_[d,0.,0.]
    def f(t):
        w,D,g=aux(y,t)
        return -w,-g
    for i in ix:
        a=P[:,i]
        if full:a=np.r_[a,.0032,.0014]
        s=minimize(f,a,jac=True,method='BFGS',options=dict(gtol=5.e-11,maxiter=65))
        if -s.fun>top:
            top=-s.fun;d=s.x
    return top-target(y,b)[0],d
def run(job):
    seed,b=job
    rng=np.random.default_rng(seed)
    isreal=seed%3!=2
    J=seed//3
    mi=[.001,.012,.05,.125][J%4];bias=[.08,.19,.36][J%3]
    W=unit(random_vec(rng,(4,4)))
    if isreal:W=unit(W.real)
    if seed%2:
        r=rng.uniform(.13,.65);s=rng.uniform(-.44,.44);t=rng.uniform(.04,.35)
        y=np.kron(I2+r*Z,I2+s*Z)+t*(b*obs[1,1]+np.sqrt(1-b*b)*obs[2,2])
        l,V=np.linalg.eigh(y.real)
        W=V*np.sqrt(l.clip(.0002))/2+.045*W
    x=W.ravel() if isreal else pack(W)
    P=grid(b,10)
    for i in range(10):
        v=minimize(worst,x,args=(P,b,[600.,9000.,180000.,8.e6][min(i,3)],mi,bias),jac=True,
                   method='L-BFGS-B',options=dict(maxiter=130,ftol=1.e-14,gtol=1.e-9,maxcor=14))
        x=v.x
        y=make(x)[1]
        val,d=best(y,b,14,full=not isreal,starts=3)
        if len(d)>len(P):P=np.vstack([P,0*P])
        if len(d)<len(P):d=np.r_[d,0.,0.]
        P=np.c_[P,d]
    r,y,_=make(x)
    val,d=best(y,b,24,full=True,starts=7)
    score=aux(y,np.array([[-np.pi/4.,np.pi/4.],[np.arccos(b),-np.arccos(b)]]))[0]-target(y,b)[0]
    gap=info(r)['quant']-target(y,b)[0]
    return dict(seed=seed,b=b,mi=mi,bias=bias,real=isreal,lower=val,angles=d.tolist(),gap=gap,
                ordinary=score.tolist(),x=x.tolist(),measured=target(y,b)[0])
def verify():
    rng=np.random.default_rng(8101)
    for n in [16,32]:
        x,d=rng.normal(size=(2,n))
        r,y,_=make(x)
        a,v=rng.normal(size=(2,4));h=1.e-5
        if abs((aux(y,a+h*v)[0]-aux(y,a-h*v)[0])/(2*h)-aux(y,a)[2]@v)>2.e-7:raise ValueError('angle')
        b=np.sqrt(1/3)
        P=rng.normal(size=(4,12))
        def f(t):return worst(t,P,b,200.,.06,.17)
        if abs((f(x+h*d)[0]-f(x-h*d)[0])/(2*h)-f(x)[1]@d)>2.e-7:raise ValueError('outer')
        def A(t):return np.linalg.eigh(np.einsum('k,kij->ij',dirs(t),sig[1:]))[1]
        B=[(A(i*np.pi/4),A(i*np.arccos(b))) for i in [1,-1]]
        t=info(r,bases=B)
        if abs(target(y,b)[0]-t['q']-t['r'])>1.e-13:raise ValueError('target')
        if np.max(aux(y,P)[0])>t['quant']+1.e-12:raise ValueError('DPI')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=3);p.add_argument('--starts',type=int,default=36)
    a=p.parse_args()
    verify()
    with ProcessPoolExecutor(a.workers) as pool,open('results/angles.jsonl','w') as f:
        for b in [np.sqrt(1/3),.5]:
            jobs=[(84519+i,b) for i in range(a.starts if b!=.5 else max(4,a.starts//4))]
            for r in pool.map(run,jobs):
                print(json.dumps(r),file=f,flush=True)
                print(r['seed'],r['b'],r['ordinary'],r['lower'],r['gap'],flush=True)
