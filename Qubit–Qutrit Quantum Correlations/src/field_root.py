"""A relaxation using square roots of the two measured blocks.
This tests a sufficient condition. The optimization variables need
not have a positive joint completion. Negative scores are not violations.
"""
from cqc import *
from coherence_relax import adj,Rm
from field_global import point
from concurrent.futures import ProcessPoolExecutor
from scipy.optimize import minimize
import math,json,argparse

sg=np.array([1.,-1.])

def root_loss(W,mode='sbt'):
    # W contains the Hermitian square roots of the measured blocks in R.
    # The Gibbs/Hellinger bound leaves only one scalar per (block,row).
    a=(abs(W)**2).sum(2).clip(1.e-30)
    d=a/a.sum(0)
    q=np.log(d)
    h=q[:,:,None]-q[:,None,:]
    s=h/4
    k=np.exp((q[:,:,None]+q[:,None,:])/4)
    if mode=='sbt':
        k*=np.divide(s,np.sinh(s),out=1-s*s/6,where=abs(s)>1.e-6)
        f=1+np.divide(1.,s,out=np.zeros_like(s),where=abs(s)>1.e-5)-np.divide(
           1.,np.tanh(s),out=s/3,where=abs(s)>1.e-5)
    elif mode=='geo':f=1.
    elif mode=='avg':
        z=np.sqrt(d)
        f=2*z[:,:,None]/(z[:,:,None]+z[:,None,:])
        k=.5*(z[:,:,None]+z[:,None,:])
    else:raise ValueError(mode)
    V=(k*W).sum(0)
    g=-2*V*k
    dq=.5*((g.conj()*W).real*f).sum(2)
    g+=((dq-d*dq.sum(0))/a)[:,:,None]*2*W
    return 1.-np.vdot(V,V).real,.5*(g+adj(g))

def field(v,n,c,mode='sbt',wt=1.,order=0.,detail=False):
    R=Rm(n,c)
    K=unpack(v[n+2:],2*n).reshape(2,n,n)
    K=.5*(K+adj(K))
    norms=np.linalg.norm(K,axis=(1,2))
    E=K/norms[:,None,None]
    q=(abs(E)**2).sum(2)
    # Only the two registered conditional laws and Alice marginal are fixed.
    t=np.tanh(v[2:2+n])
    a=np.tanh(v[0]);co=np.cos(v[1]);si=np.sin(v[1])
    z0=.5*q.sum(0)@t;omega=.5*(q[0]-q[1])@t
    u=a*co*omega
    z=(z0+u*np.sqrt(1+u*u-z0*z0))/(1+u*u)
    rad=np.sqrt(max(1-z*z,1.e-16))
    b0=rad*a
    x=b0*co
    p=(1+sg*x)/2
    pq=p@q
    r2=b0*b0+z*z
    r=math.sqrt(max(r2,1.e-30))
    T=math.atanh(min(r,1-1.e-15))/r
    Tp=(1./max(1.-r2,1.e-15)-T)/(2*r2) if r2>1.e-6 else 1./3+2*r2/5
    b=b0*T
    us,g,ub,ut,dg,As,hs,rs=np.array([point(b,h) for h in t]).T
    gp=point(b,z)
    J=pq@g-gp[1]
    D=co*Z+si*Y
    Q=us[:,None,None]*D+t[:,None,None]*X
    hh=np.sqrt(1.+As)
    A=(hh[:,None,None]*I2+Q/hh[:,None,None])/2.
    # Tr(sqrt(A) E sqrt(A) E)
    GE=-2*np.einsum('ist,jts,tij->sij',A,A,E)
    gt=.5*np.vdot(GE,E).real
    GA=-2*np.einsum('sij,jst,tji->ist',E,A,E)
    U=(adj(R)@E@R)*np.sqrt(p[:,None,None])
    loss,GU=root_loss(U,mode)
    cost=J+1.+gt+wt*loss
    if detail:
        return dict(b=b,x=x,z=z,y=b0*si,t=t.tolist(),p=pq.tolist(),J=J,loss=loss,field=1.+gt,
                    score=cost,norm=norms.tolist(),eigen=np.linalg.eigvalsh(E).tolist())
    GU*=wt
    GE+=R@GU@adj(R)*np.sqrt(p[:,None,None])
    gp0=.5*(GU.conj()*U).real.sum((1,2))/p
    ga=(GA.conj()*I2).real.sum((1,2))
    gU=(GA.conj()*D).real.sum((1,2))/(2*hh)
    gt=(GA.conj()*X).real.sum((1,2))/(2*hh)
    gr=(ga-(GA.conj()*Q).real.sum((1,2))/hh**2)/(4*hh)
    gth=((GA.conj()*(-si*Z+co*Y)).real.sum((1,2))*us/(2*hh)).sum()
    du=gU-gr*us/As
    gb=gp[0]-pq@us+du@ub
    gt=gt-gr*t/As+du*ut+pq*dg
    gz=-gp[4]+2*b0*z*Tp*gb
    gb0=gb*(T+2*b0*b0*Tp)
    gx=.5*sg@(gp0+q@g)
    penalty=max(0.,abs(x)-abs(z))
    if order:
        cost+=order*penalty*penalty
        gx+=2*order*penalty*np.sign(x)
        gz-=2*order*penalty*np.sign(z)
    coeff=a*z/rad
    dz=(gz-coeff*(gb0+co*gx))/(1+coeff*omega*co)
    gx+=omega*dz
    gth-=b0*si*gx
    gv=(gb0+co*gx)*rad*(1-a*a)
    gt+=dz*pq
    GE+=2*E*p[:,None,None]*(g+dz*t)[None,:,None]
    GR=.5*(GE+adj(GE))
    GR=(GR-E*(GR.conj()*E).real.sum((1,2))[:,None,None])/norms[:,None,None]
    return cost,np.r_[gv,gth,gt*(1-t*t),pack(GR)]

def check():
    rng=np.random.default_rng(18210)
    for n in (2,3,4):
        for _ in range(5):
            v,d=rng.normal(size=(2,2+n+4*n*n))
            for mode in ['sbt','geo','avg']:
                def f(x):return field(x,n,-1/3,mode,.87,1.)
                if n==2:v[0]*=.6
                eps=2.e-6
                diff=(f(v+eps*d)[0]-f(v-eps*d)[0])/(2*eps)
                j,h=f(v)
                if abs(h@d-diff)>3.e-7:raise ArithmeticError((n,j,h@d,diff,mode))
def start(n,c,k):
    rng=np.random.default_rng(k)
    R=Rm(n,c)
    theta=.0 if k%3 else rng.uniform(-.7,.7)
    z=rng.uniform(.17,.64);w=rng.uniform(.035,.27)
    ts=z+rng.uniform(-1.,1.,n)*w
    y=rng.uniform(.17,.76)
    E=np.stack([np.eye(n)]*2).astype(complex)
    m=rng.uniform(.015,.17)
    if k%6==1:
        E=random_vec(rng,E.shape)
        ts=rng.uniform(-.92,.92,n)
    elif n==4:
        M=np.array([[1,0,1,0],[0,1,0,1],[1,0,-1,0],[0,-1,0,1]],complex)/np.sqrt(2.)
        for i,s in enumerate([1.,-1.]):
            E[i]=M@np.diag([np.sqrt(1-s*m),np.sqrt(1+s*m),.005,.005])@adj(M)
        ts=z+w*np.array([1,-1,1,-1])
    else:
        q=ket(n);r=R[:,0]
        t=unit(r-q*np.vdot(q,r))
        P=proj(q)+proj(t)
        l=rng.choice([.005,.18,.7,.998]) if n==3 else 1.
        B=np.sqrt(l/2)*P+np.sqrt(1-l)*(np.eye(n)-P)
        if n==3 and k%2:
            D=proj(r)
            ts=np.r_[z+w,z,z]
            sgn=-1
        else:
            ts=np.r_[z+w,z-w*np.ones(n-1)]
            D=2*proj(r)-P
            sgn=1
        for i,s in enumerate([1.,-1.]):
            E[i]=(np.eye(n)+sgn*s*m*D)@B
    E+=.003*random_vec(rng,E.shape)
    if k%4==0:E=E.real+0j
    return np.r_[y,theta,np.arctanh(ts),pack(E/np.linalg.norm(E))]
def run(job):
    n,c,k,mode,wt,order=job
    v=start(n,c,k)
    o=minimize(field,v,args=(n,c,mode,wt,order),jac=True,method='L-BFGS-B',
       bounds=[(.0001,2.),(-1.57,1.57)]+[(-3.,3.)]*n+[(None,None)]*(4*n*n),
       options=dict(gtol=1.e-9,ftol=2.e-14,maxiter=265,maxcor=22))
    return dict(n=n,c=c,k=k,mode=mode,wt=wt,order=order,it=o.nit,val=o.fun,
                v=o.x.tolist(),**field(o.x,n,c,mode,wt,order,True))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--starts',type=int,default=20)
    p.add_argument('--workers',type=int,default=3)
    p.add_argument('--out',default='results/field-root.jsonl')
    p.add_argument('--order',type=float,default=0.)
    p.add_argument('--weights',type=float,nargs='+',default=[1.])
    p.add_argument('--modes',nargs='+',default=['sbt'])
    args=p.parse_args();check()
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for mode in args.modes:
            for wt in args.weights:
                for n,c in [(3,0.),(2,-1/3),(4,0.),(2,-.5)]:
                    rows=list(pool.map(run,[(n,c,13710+j,mode,wt,args.order) for j in range(args.starts)]))
                    for row in rows:print(json.dumps(row),file=f,flush=True)
                    best=min(rows,key=lambda v:v['val'])
                    print(n,c,mode,wt,sum(r['val']<-1.e-7 for r in rows),{k:v for k,v in best.items() if k not in ['v','p','eigen','norm']},flush=True)
