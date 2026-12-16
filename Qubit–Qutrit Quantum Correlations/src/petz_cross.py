"""Test combinations of analytic lower bounds in the two crossed directions.
These searches target sufficient conditions. They are not sign certificates.
"""
import markov as mk
from cqc import *
from dual_rate import choices,adj
from search import logm_pos,likelihood
from concurrent.futures import ProcessPoolExecutor
from scipy.optimize import minimize
import argparse,json

def loss(mats,mode):
    n=len(mats[0]);b=sum(mats)
    t,dt,lb=mk.root(b)
    q=b.diagonal().real.clip(1.e-21)
    if mode in ['metric','sld']:
        # Curvature of x^2/2 inside -h(x). Use the inverse Simpson mean or SLD.
        w,V=np.linalg.eigh(b);w=w.clip(1.e-22)
        a=(1./3 if mode=='metric' else 1.)
        h=mats[0]-mats[1]
        f=h.diagonal().real/q
        L=a*.5*(w[:,None]+w)+(1.-a)*np.sqrt(w[:,None]*w)
        D=mk.herm(V@((adj(V)@h@V)/L)@adj(V))
        g=D-np.diag(f)
        v=.5*np.vdot(g,h).real
        r=(np.diag(f*f)-a*(D@D))/2-(1.-a)*dt(D@t@D)
        return v,[r+g,r-g]
    val=0.;gs=[]
    joint=np.zeros_like(t)
    for m in mats:
        p=m.diagonal().real.clip(1.e-21)
        r,dr,lm=mk.root(m)
        z=np.sqrt(p/q)
        if mode=='exact':
            g=lm-lb-np.diag(2*np.log(z))
            val+=np.vdot(m,g).real;gs.append(g)
            continue
        if mode=='petz':
            w=r-z[:,None]*t
            val+=np.vdot(w,w).real/n
            h=2*w/n
            joint-=mk.herm(z[:,None]*h)
            gz=-np.einsum('ij,ij->i',h.conj(),t).real
            g=dr(h)
        elif mode=='skew':
            w=(z[:,None]-z)*t
            val+=.5*np.vdot(w,w).real
            joint+=w*(z[:,None]-z)
            gz=2*np.einsum('ij,ij->i',w.conj(),t).real
            g=np.zeros_like(m)
        else:raise ValueError(mode)
        gs.append(g+np.diag(gz*z/(2*p)))
        # keep diagonal contribution separate until after the square-root derivative
        if len(gs)==1:gb=np.zeros(n)
        gb-=gz*z/(2*q)
    if mode!='exact':
        joint=dt(joint)+np.diag(gb)
        gs=[g+joint for g in gs]
    return val,gs

def scores(y,c,mode,detail=False):
    n=len(y)//2
    tag,pen=mode.split('/')
    if tag=='weak':mult=.5;tag='linear'
    elif tag=='sym':mult=1.;tag='simple'
    else:mult=1.
    g,H=mk.scores(y,c,'none')
    results=[]
    choices0=choices(n,c)
    for k in (0,1):
        U=np.kron(choices0[1-k][0],choices0[k][1])
        if tag=='zero':t=0.;M=np.zeros_like(y)
        elif mode.startswith('sym/'):
            z=adj(U)@y@U
            t,M,_=mk.markov(z,tag)
            t,M=1-np.exp(-t),np.exp(-t)*M
        else:
            t,M,_=mk.markov(adj(U)@y@U,tag)
        W=choices0[1-k][2]
        m=adj(W)@y@W;ms=m[:n,:n],m[n:,n:]
        v,D=loss(ms,'exact')
        u,G=loss(ms,pen)
        K=np.zeros_like(y)
        K[:n,:n]=G[0]-D[0];K[n:,n:]=G[1]-D[1]
        a=g[k]-v
        results.append([a+u+mult*t,H[k]+W@K@adj(W)+mult*U@M@adj(U),a,v,u,mult*t])
    if detail:
        return np.array([[v[0],*v[2:]] for v in results])
    return np.array([v[0] for v in results]),np.array([v[1] for v in results])

def cost(x,n,c,mode,temp,bias,minimum):
    W=unpack(x,2*n);y=gram(W)
    s,G=scores(y,c,mode)
    if temp==0.:
        v=s.mean();g=G.mean(0)
    else:
        p=np.exp(temp*(s-s.max()))
        v=s.max()+np.log(p.sum()/2)/temp
        g=np.einsum('i,ijk->jk',p/p.sum(),G)
    if bias or minimum:
        a,b=reduce(y)
        for N,(_,_,U) in zip((Z,X),choices(n,c)):
            z=np.vdot(a,N).real
            if abs(z)<bias:
                v+=2*(bias-abs(z))**2
                g+=4*(abs(z)-bias)*np.sign(z)*np.kron(N,np.eye(n))
            m=np.diag(adj(U)@y@U).real.reshape(2,n)
            L,J=likelihood(m)
            if J<minimum:
                v+=30*(minimum-J)**2
                g+=60*(J-minimum)*(U*L.ravel())@adj(U)
    r=g@W;k=np.vdot(W,W).real
    return v,pack(2*(r-W*np.vdot(W,r).real/k)/k)

def check():
    rng=np.random.default_rng(43252)
    for n,c in [(2,-1/3),(3,0.),(4,0.)]:
        for _ in range(3):
            x,d=rng.normal(size=(2,8*n*n))
            h=1.e-5;y=gram(unpack(x,2*n))
            for mode in ['sym/petz','linear/exact','linear/skew','weak/petz','full/petz','linear/sld','sym/metric']:
                def f(x):return cost(x,n,c,mode,140.,.33,.03)
                t=(f(x+h*d)[0]-f(x-h*d)[0])/(2*h)-f(x)[1]@d
                if abs(t)>5.e-8:raise ArithmeticError((n,mode,t))
                P=scores(y,c,mode,True)
                if np.min(P[:,2]-P[:,3])<-1.e-12:raise ArithmeticError('loss')
                if mode=='linear/exact' and max(abs(P[:,0]-mk.scores(y,c,'linear')[0]))>1.e-12:
                    raise ArithmeticError('equality')
def run(job):
    n,c,mode,seed,hard=job
    w=mk.seed(seed,n,c)
    bias,mi=[(.12,.003),(.27,.02),(.05,.0004),(0.,0.)][(seed//3)%4]
    for t in ([0.,1.e4,1.e6] if hard else [0.]):
        o=minimize(cost,w,args=(n,c,mode,t,bias,mi),jac=True,method='L-BFGS-B',
                   options=dict(ftol=1.e-15,gtol=3.e-10,maxiter=180,maxcor=18))
        w=o.x
    y=gram(unpack(w,2*n))
    P=scores(y,c,mode,True)
    z=info(y,bases=[(W,J) for W,J,_ in choices(n,c)])
    return dict(n=n,c=c,seed=seed,mode=mode,hard=hard,bias=bias,minimum=mi,scores=P.tolist(),
                score=max(P[:,0]) if hard else np.mean(P[:,0]),w=w.tolist(),**z)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=3);p.add_argument('--starts',type=int,default=12)
    p.add_argument('--out',default='results/petz-cross.jsonl')
    p.add_argument('--modes',nargs='+',default=['sym/petz','linear/petz','linear/skew','linear/exact'])
    args=p.parse_args()
    check()
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as file:
        for n,c in [(2,-1/3),(3,0.),(2,-.48)]:
            for mode in args.modes:
                for hard in [False,True]:
                    jobs=[(n,c,mode,12867+i,hard) for i in range(args.starts)]
                    r=list(pool.map(run,jobs))
                    for m in r:print(json.dumps(m),file=file,flush=True)
                    z=min(r,key=lambda m:m['score'])
                    print('case',n,c,mode,hard,{k:v for k,v in z.items() if k not in ('n','c','mode','w')},flush=True)
