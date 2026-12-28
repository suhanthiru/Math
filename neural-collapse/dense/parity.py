"""Smallest possible balanced supports. Every trajectory recomputes every gate."""
from train import *
from functools import lru_cache
from itertools import product
import time
CLASSES=(4,6,8,12)
N=2
WD=2.
EPS=(1.e-3,1.e-5,1.e-8)
ETA=(.0005,.0015,.003)
SEEDS=range(4100,4108)
def design(k):
    p=k-1
    assert p%2 and all(p%i for i in range(2,int(p**.5)+1))
    Q=sorted({(x*x)%p for x in range(1,p)})
    z=np.zeros((2*p,k),bool)
    for x in range(p):
        z[x,[(j+x)%p for j in Q]+[p]]=True
        z[p+x,[(j+x)%p for j in Q]+[x]]=True
    r=k-1
    lam=k//2-1
    a=z.astype(int)
    np.testing.assert_array_equal(a.T@a,lam+(r-lam)*np.eye(k))
    np.testing.assert_array_equal(a.sum(1),np.full(len(a),k//2))
    return z

@lru_cache(None)
def target(k,eps):
    X,Y=data(k,N)
    pos=design(k)
    T=lambda u:u/(WD*(eps+u))
    def step(q):
        lo,hi=0.,1/WD
        for it in range(80):
            a=(lo+hi)/2
            h=T(q*a)+T(q*a/N)
            if T(q*h/2)>a:lo=a
            else:hi=a
        return a,h
    left=WD*eps/np.sqrt((1+1/N)/2)
    right=1/k
    assert left<right
    for it in range(75):
        q=.5*(left+right)
        a,h=step(q)
        if k*a*h+np.log(q)-np.log1p(-(k-1)*q)>0:right=q
        else:left=q
    aa=T(q*a)
    ai=T(q*a/N)
    bpos=np.repeat(pos.T,N+1,0)
    A=np.zeros_like(bpos,dtype=float)
    A[bpos]=ai
    A[::N+1,:]=pos.T*aa
    W=np.where(pos,a,-a)
    H=X@A
    Z=H@W
    pp=np.exp(Z-Z.max(-1,keepdims=True))
    pp/=pp.sum(-1,keepdims=True)
    G=(pp-Y)/len(Y)
    ga=X.T@((G@W.T)*(H>0))
    gw=H.T@G
    err=max(np.max(abs(WD*x+g/(abs(g)+eps))) for x,g in ((A,ga),(W,gw)))
    assert err<1.e-12
    return A,W,bpos,q,h,err

@lru_cache(None)
def derivatives(k,eps):
    X,Y=data(k,N)
    A,W,pos,q,h,err=target(k,eps)
    m=len(W)
    index=np.flatnonzero(pos.ravel())
    da=len(index)
    params=np.r_[A.ravel()[index],W.ravel()]
    d=len(params)
    H=np.zeros((d,d))
    g=np.zeros(d)
    for x,y in zip(X,Y):
        hidden=x@A
        z=hidden@W
        e=np.exp(z-z.max())
        e/=e.sum()
        jh=np.kron(x[:,None],np.eye(m))[index]
        dz=np.r_[jh@W,np.kron(hidden[:,None],np.eye(k))]
        H+=dz@(np.diag(e)-np.outer(e,e))@dz.T
        g+=dz@(e-y)
        correction=np.kron(jh,(e-y)[None,:])
        H[:da,da:]+=correction
        H[da:,:da]+=correction.T
    H/=len(X);g/=len(X)
    np.testing.assert_allclose(WD*params,-g/(abs(g)+eps),atol=1.e-12,rtol=0)
    def grad(p):
        A=np.zeros(pos.shape)
        A[pos]=p[:da]
        W=p[da:].reshape(m,k)
        h=X@A
        pp=np.exp(h@W)
        pp/=pp.sum(1,keepdims=True)
        d=(pp-Y)/len(X)
        return np.r_[(X.T@(d@W.T))[pos],(h.T@d).ravel()]
    maxerr=0.
    for v in np.random.default_rng(4003).normal(size=(4,d)):
        v/=np.linalg.norm(v)
        est=(grad(params+1.e-5*v)-grad(params-1.e-5*v))/.00002
        maxerr=max(maxerr,abs(est-H@v).max())
    assert maxerr<1.e-10
    return H,g,maxerr

def predict(job):
    k,eps=job
    A,W,_,q,h,err=target(k,eps)
    H,g,herr=derivatives(k,eps)
    d=abs(g)+eps
    b1,b2=.9,.999
    I=np.eye(len(g))
    Z=np.zeros_like(I)
    m=np.c_[(1-b1)*H,b1*I,Z]
    v=np.c_[(1-b2)*H,Z,b2*I]
    t=(m-(abs(g)/d)[:,None]*v)/d[:,None]
    potential=np.linalg.eigvalsh(H+np.diag(WD*d*d/eps))[0]
    scaled=np.linalg.eigvalsh(H/np.sqrt(np.outer(d,d)))[0]
    results=[]
    for eta in ETA:
        J=np.r_[np.c_[(1-eta*WD)*I,Z,Z]-eta*t,m,v]
        e=np.linalg.eigvals(J)
        dominant=e[np.argmax(abs(e))]
        results.append(dict(k=k,n=N,width=len(W),eps=eps,eta=eta,decay=WD,h=h,a=W.max(),q=q,
                margin=k*h*W.max(),resid=err,hessian_check=herr,potential_min=potential,
                scaled_min=scaled,dimension=len(J),radius=abs(dominant),re=dominant.real,
                im=abs(dominant.imag),outside=int(np.sum(abs(e)>1+1.e-10))))
    return results

def draw(k,seed):
    rng=np.random.default_rng(seed)
    m=2*(k-1)
    A=rng.uniform(.005*(1-.008),.005*(1+.008),size=(k*(N+1),m))
    perm=rng.permutation(m)
    W=np.where(design(k)[perm],.25,-.25)+rng.uniform(-.002,.002,size=(m,k))
    W[:,0]+=.012
    return A,W,perm

def train_case(job,steps=None):
    k,eps,eta=job
    X,Y=data(k,N)
    lr=eta
    cfg=policy('adamw',eta,WD)
    cfg.update(eps=eps)
    final=int(np.ceil(50./lr)) if steps is None else steps
    grid={0,1,2,3,4,5,6,8,10,15,20,30,40,50,100,200,500,1000,2000,5000,10000,
          15000,20000,30000,40000,50000,60000,80000,100000,int(np.ceil(50./lr)),120000,140000,160000,180000,200000,250000,300000,final}
    A,W,perm=[np.stack(q) for q in zip(*(draw(k,seed) for seed in SEEDS))]
    oa,ow=Stepper(A,cfg),Stepper(W,cfg)
    astar,wstar,pmask,*_=target(k,eps)
    at=astar[:,perm].transpose(1,0,2)
    wt=wstar[perm]
    activemask=pmask[:,perm].transpose(1,0,2)
    predicted=np.repeat(design(k)[perm].transpose(0,2,1),N,axis=1)
    previous=np.ones_like(predicted)
    last_bad=np.full(len(SEEDS),-1)
    last_off=last_bad.copy()
    last_change=last_bad.copy()
    moves=np.zeros(len(SEEDS),int)
    results=[]
    for t in range(final+1):
        pre=X@A
        gate=pre>0
        changes=(gate!=previous).sum((1,2))
        moves+=changes
        last_change[changes>0]=t
        previous=gate
        miss=(gate!=predicted).sum((1,2))
        last_off[miss>0]=t
        H=np.maximum(pre,0)
        z=H@W
        ties=np.sum(z>=(Y*z).sum(2,keepdims=True),axis=2)>1
        last_bad[ties.any(1)]=t
        if t in grid:
            ce,bad,margin=scores(z,Y)
            assert np.array_equal(ties.sum(1),bad)
            ae=abs(A-at)
            we=abs(W-wt).max((1,2))
            active=np.maximum((ae*activemask).max((1,2)),we)
            error=np.maximum(ae.max((1,2)),we)
            for s,seed in enumerate(SEEDS):
                results.append(dict(k=k,n=N,width=W.shape[1],eps=eps,eta=eta,seed=seed,steps=final,
                     t=t,ce=ce[s],errors=bad[s],last_bad=last_bad[s],margin=margin[s],
                     mismatched=miss[s],last_off=last_off[s],last_change=last_change[s],
                     changes=moves[s],param_error=error[s],active_error=active[s],**geometry(H[s],W[s],k,N)))
        if t==final:break
        g=np.exp(z-z.max(2,keepdims=True))
        g/=g.sum(2,keepdims=True)
        g[:,Y.astype(bool)]=0.
        g[:,Y.astype(bool)]=-g.sum(2)
        g/=len(Y)
        oa.update(A,X.T@((g@W.transpose(0,2,1))*gate),t+1)
        ow.update(W,H.transpose(0,2,1)@g,t+1)
    return results

def check(job):return train_case(job,steps=200)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('suite',choices=['predict','check','main'])
    p.add_argument('--workers',type=int,default=2)
    args=p.parse_args()
    pred=args.suite=='predict'
    name={'predict':'parity_targets','check':'parity_check','main':'parity'}[args.suite]
    fn={'predict':predict,'check':check,'main':train_case}[args.suite]
    jobs=list(product(CLASSES,EPS)) if pred else list(product(CLASSES,EPS,ETA))
    out=[]
    start=time.perf_counter()
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for i,rows in enumerate(pool.map(fn,jobs),1):
            out+=rows
            if pred:stats=[(r['eta'],round(r['radius'],7),r['outside']) for r in rows]
            else:
                e=rows[-len(SEEDS):]
                stats=[max(r['errors'] for r in e),max(r['mismatched'] for r in e),max(r['param_error'] for r in e)]
            print(i,len(jobs),jobs[i-1],stats,flush=True)
            save(OUT/(name+'.csv'),out)
    print('seconds',time.perf_counter()-start,flush=True)
