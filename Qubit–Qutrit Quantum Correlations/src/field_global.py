"""A field-based sufficient test beyond the tracial plane. Exploratory only.
An upper-bound failure does not imply negative CQC. Both unpenalized values
and the normalized Gibbs states are checked and recorded separately.
"""
from cqc import *
from dual_rate import adj,traceless,gibbs,rows,choices
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
import math as mt
import json,argparse

def point(b,t):
    # Minimize f(hypot(t,u))-f(t)-b*u at fixed t. Return its analytic derivatives.
    q=mt.sqrt(1.-t*t)
    L=mt.atanh(t)
    w=mt.copysign(mt.hypot(L,b*t/q),t)
    for j in range(25):
        h=max(mt.hypot(w,b),1.e-16)
        r=mt.tanh(h);y=w*r/h;u=b*r/h
        a=2*mt.exp(-h)/(1+mt.exp(-2*h))
        if abs(y-t)<5.e-15:break
        w+=(t-y)*h*h/(b*b*r/h+w*w*a*a)
    if abs(y-t)>1.e-10:raise ArithmeticError(('curve',b,t,h,y))
    delta=(1-r/h)/(r*r) if h>.0003 else 1/3+4*h*h/45
    D=1-y*y-delta*u*u
    db=(r/h)*(a*a)/max(D,1.e-300)
    dt=-(1-delta)*u*y/max(D,1.e-300)
    # log cosh h for large h
    g=w*t-(h+mt.log1p(mt.exp(-2*h))-mt.log(2.))-t*L-mt.log(q)
    return u,g,db,dt,w-L,a,h,r
def expmt(l):
    d,V=np.linalg.eigh(l)
    e=np.exp(d)
    h=d[:,None]-d
    G=np.divide(e[:,None]-e,h,out=(e[:,None]+e)/2,where=abs(h)>2.e-7)
    return (V*e)@adj(V),lambda Z:V@(G*(adj(V)@Z@V))@adj(V)
def evaluate(v,n,c,mode,order=0.,full=False):
    b,theta=v[:2];co,si=np.cos(theta),np.sin(theta)
    t=np.tanh(v[2:2+n])
    W,R,U=choices(n,c)[1]
    M,N=traceless(n)
    H=np.einsum('i,ijk->jk',v[n+2:n+1+n*n],M)
    beta,ln,dbeta=gibbs(H)
    p=beta.diagonal().real
    z=t@p
    pts=[point(b,h) for h in t]
    us,gs,db,dt,dg,As,hs,rs=np.array(pts).T
    u,g,b0,t0,g0,a0,h0,r0=point(b,z)
    x=co*u
    J=p@gs-g
    q=(adj(R)@beta@R).diagonal().real
    V,pull=rows((1+x)/2,q,v[1+n*n+n:]@N)
    logB=np.kron(I2,H-ln*np.eye(n))+(U*V.ravel())@adj(U)
    L=co*X+si*Y
    Q=np.kron(L,np.diag(us))+np.kron(Z,np.diag(t))
    Ar=(np.kron(I2,np.diag(np.sqrt(1+As)))+Q*np.tile((1+As)**(-.5),2))/2
    logA=np.kron(I2,np.diag(-hs-np.log1p(np.exp(-2*hs))))+Q*np.tile(hs/rs,2)
    if mode=='exp' or full:
        y,h,_=gibbs(logA+logB)
    if mode!='exp' or full:
        Br,fre=expmt(logB/2)
        T=np.trace(Ar@Br@Ar@Br).real
    if full:
        E=info(y,bases=[(a,b) for a,b,_ in choices(n,c)])
        return dict(x=x,z=z,ymean=si*u,J=J,T=T,score=J+1-T,logarithmic=J-np.log(T),
                    sharp=J-h,beta=save_matrix(beta),p=p.tolist(),t=t.tolist(),**E)
    if mode=='exp':
        G=K=-y;score=J-h
        # d log A on the curve: expectation of -u db + (Z-t)dw
        gk=reduce(G)[1].diagonal().real
        gwt=(G[:n,:n]-G[n:,n:]).diagonal().real-t*gk
        da=1/(1-t*t-delta_values(hs,rs)*us*us)
        gb=np.vdot(np.kron(L,np.eye(n)),G).real-np.sum(us*gk)-gwt@dt
        gt=gwt*da
        qtheta=(np.vdot(np.kron(-si*X+co*Y,np.eye(n)),G).real*b)
    else:
        mult=1./T if mode=='log' else 1.
        G=-2*mult*(Br@Ar@Br)
        K=-mult*fre(Ar@Br@Ar)
        score=J+1-T if mode=='gt2' else J-np.log(T)
        # differentiate sqrt(tau)=1/2(sqrt(1+a)I+(u X+t Z)/sqrt(1+a))
        hd=(1+As)**.5
        gk=reduce(G)[1].diagonal().real
        gu=np.einsum('iajb,ji->a',G.reshape(2,n,2,n)*np.eye(n)[None,:,None,:],L).real
        gz=(G[:n,:n]-G[n:,n:]).diagonal().real
        gr=(gk-(gu*us+gz*t)/hd**2)/(4*hd)
        # da/db= -u/a *du/db, da/dt=-a*t/D
        ga=np.maximum(1-t*t-delta_values(hs,rs)*us*us,1.e-30)
        gb=np.dot(gu/(2*hd),db)-np.sum(gr*us*As*rs/hs/ga)
        gt=(gz+gu*dt)/(2*hd)-gr*t*As/ga
        qtheta=np.vdot(np.kron(-si*X+co*Y,np.diag(us/(2*hd))),G).real
    Gbeta=reduce(K)[1]-np.trace(K).real*beta
    dx,dq,dU=pull((adj(U)@K@U).diagonal().real.reshape(2,n))
    dx*=.5
    dz=0.
    if order and abs(x)>abs(z):
        s=abs(x)-abs(z)
        score+=order*s*s;dx+=2*order*s*np.sign(x);dz-=2*order*s*np.sign(z)
    gb+=u-p@us+dx*co*b0
    qtheta-=dx*si*u
    dz+=dx*co*t0-g0
    gt+=p*(dg+dz)
    dP=gs+t*dz
    Gbeta+=dbeta(np.diag(dP)+(R*dq)@adj(R))
    grad=np.r_[gb,qtheta,gt*(1-t*t),np.einsum('ijk,kj->i',M,Gbeta).real,N@dU]
    return score,grad

def delta_values(h,r):
    return np.where(h>.0003,(1-r/h)/(r*r),1/3+4*h*h/45)
def check():
    rng=np.random.default_rng(7718)
    for n,c in [(2,-1/3),(3,0.),(4,0.)]:
        for _ in range(4):
            v,d=rng.normal(size=(2,n*n+2*n))
            h=1.e-5
            for mode in ['gt2','log','exp']:
                f=lambda x:evaluate(x,n,c,mode,.8)
                p=(f(v+h*d)[0]-f(v-h*d)[0])/(2*h)
                if abs(p-f(v)[1]@d)>5.e-8:raise ArithmeticError((n,c,mode,p,f(v)[1]@d))
            m=evaluate(v,n,c,mode,0.,True)
            if m['sharp']+1.e-12<m['logarithmic']:raise ArithmeticError('GT2')
def run(job):
    n,c,mode,order,seed=job
    rng=np.random.default_rng(seed)
    x=rng.normal(size=n*n+2*n)
    x[0]=rng.uniform(.04,1.7)
    x[1]=0. if seed%4!=2 else rng.uniform(-1.2,1.2)
    x[2:n+2]*=rng.choice([.15,.45,1.4])
    if seed%3!=0 and n>=3:
        q=ket(n,0);r=unit(np.ones(n))
        v=unit(r-q*(q@r))
        A=proj(q)+proj(v)
        x[n+2:1+n*n+n]+=rng.choice([-1.,1.])*rng.uniform(3.,10.)*np.einsum('ijk,kj->i',traceless(n)[0],A).real
    if seed%5==2:x[2:n+2]=.35+rng.normal(size=n)*.05
    lo=[(.0001,5.),(-np.pi/2,np.pi/2)]+[(-4.,4.)]*n+[(-12.,12.)]*(n*n-1)+[(-8.,8.)]*(n-1)
    o=minimize(evaluate,x,args=(n,c,mode,order),jac=True,method='L-BFGS-B',bounds=lo,
               options=dict(ftol=1.e-15,gtol=3.e-10,maxcor=23,maxiter=425))
    m=evaluate(o.x,n,c,mode,0.,True)
    return dict(n=n,c=c,mode=mode,order=order,seed=seed,iterations=o.nit,value=o.fun,v=o.x.tolist(),**m)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--starts',type=int,default=24)
    a.add_argument('--workers',type=int,default=3)
    a.add_argument('--out',default='results/field-global.jsonl')
    args=a.parse_args()
    check()
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for n,c in [(3,0.),(2,-1/3),(4,0.)]:
            for mode,order in [('gt2',0.),('gt2',30.),('exp',30.)]:
                r=list(pool.map(run,[(n,c,mode,order,35601+i) for i in range(args.starts)]))
                for m in r:print(json.dumps(m),file=f,flush=True)
                k=min(r,key=lambda y:y['value'])
                print({i:v for i,v in k.items() if i not in ('v','beta')},flush=True)
