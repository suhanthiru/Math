"""Dense network, unconstrained updates. Batch dimension indexes independent runs."""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
from pathlib import Path
import argparse, csv, json
from concurrent.futures import ProcessPoolExecutor
import numpy as np

HERE=Path(__file__).resolve().parent
OUT=HERE/'logs'
OUT.mkdir(exist_ok=True)
MODES=('gd','momentum','sgdw','adamw','tiny_eps')
TIMES=(0,1,2,3,4,5,10,20,50,100,200,500,1000,2000,4000,8000,12000,16000,20000,30000,40000,60000,80000,100000,120000,160000,200000)

def save(path,rows):
    if not rows:
        raise RuntimeError('no records')
    path.parent.mkdir(exist_ok=True,parents=True)
    with path.open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)

def data(k,n):
    y=np.repeat(np.arange(k),n)
    X=np.zeros((len(y),k*(n+1)))
    X[np.arange(len(y)),y*(n+1)]=1
    X[np.arange(len(y)),y*(n+1)+1+np.arange(len(y))%n]=1
    return X,np.eye(k)[y]

def initial(k,n,m,seed,kind,eta):
    rng=np.random.default_rng(seed)
    d=k*(n+1)
    if kind=='fan':
        return rng.normal(size=(d,m))*np.sqrt(2/d),rng.normal(size=(m,k))/np.sqrt(m)
    if kind not in ('equal','unequal','all_on'):
        raise ValueError(kind)
    w=-rng.uniform(.19,.21,size=(m,k))
    labels=(np.arange(m)%k if kind!='unequal' else np.minimum(np.arange(m),k-1))
    labels=rng.permutation(labels)
    w[np.arange(m),labels]=rng.uniform(.78,.82,size=m)
    # No dependence of first-layer signs on the chosen winners.
    a=rng.uniform(.02,.12,size=(k,n+1,m))
    if kind!='all_on':
        a[:,1:,:]=-rng.uniform(.5,1.,size=(k,n,m))
        ix=rng.integers(1,n+1,size=(k,m))
        a[np.arange(k)[:,None],ix,np.arange(m)]=rng.uniform(.5,1.,size=(k,m))
    return (eta**2*a).reshape(d,m),w

def policy(mode,eta=.02,wd=.05):
    b1=0. if mode=='gd' else .9
    b2=.999
    eps=1e-8 if mode=='tiny_eps' else .1
    family='adamw' if mode in ('adamw','tiny_eps') else 'sgd'
    return dict(lr=eta,b1=b1,b2=b2,eps=eps,wd=wd*10 if mode=='sgdw' else wd,
                decoupled=mode in ('sgdw','adamw','tiny_eps'),family=family)

class Stepper:
    def __init__(self,x,cfg):
        self.m=np.zeros_like(x)
        self.v=np.zeros_like(x)
        self.lr=cfg['lr']
        self.b1,self.b2=cfg['b1'],cfg['b2']
        self.eps,self.wd=cfg['eps'],cfg['wd']
        self.decoupled=cfg['decoupled']
        self.adam=cfg['family']=='adamw'
    def update(self,x,g,t):
        if self.decoupled:
            x*=1-self.lr*self.wd
        else:
            g+=self.wd*x
        self.m*=self.b1
        if self.adam:
            self.m+=(1-self.b1)*g
            self.v*=self.b2
            self.v+=(1-self.b2)*g*g
            d=(self.m/(1-self.b1**t))/(np.sqrt(self.v/(1-self.b2**t))+self.eps)
        else:
            self.m+=g
            d=self.m
        x-=self.lr*d

def scores(z,y):
    k=y.shape[1]
    gap=z-(z*y).sum(-1,keepdims=True)
    gap[:,y.astype(bool)]=-np.inf
    margin=-gap.max(axis=(1,2))
    ce=np.logaddexp(0,np.logaddexp.reduce(gap,axis=2)).mean(1)
    bad=(gap.max(-1)>=0).sum(-1)
    return ce,bad,margin

def geometry(h,w,k,n,rtol=1e-8):
    # h: N x m, w: m x K
    groups=h.reshape(k,n,-1)
    means=groups.mean(1)
    M=means-means.mean(0)
    norm=np.linalg.norm
    sw=norm(groups-means[:,None,:])**2/(n*k)
    sb=norm(M)**2/k
    def unit(x):
        s=norm(x)
        return x/s if s>0 else x*np.nan
    C=np.eye(k)-1/k
    wc=w@C
    support=groups.max(1)>rtol*max(1.,h.max())
    sizes=support.sum(0)
    private=(support & (sizes==1)).sum(1)
    return dict(sw=sw,sb=sb,R=sw/sb if sb else np.nan,
                D=norm(unit(M@M.T)-unit(C)),U=norm(unit(w.T)-unit(M)),
                Uc=norm(unit(wc.T)-unit(M)),row=norm(w.sum(1)),wnorm=norm(w),
                shared=int((sizes>1).sum()),private='-'.join(map(str,private)),
                dead=int((sizes==0).sum()),minclass=int(private.min()),
                partial=int(((groups.min(1)<=rtol*max(1.,h.max())) & support).sum()))

def batch_run(job):
    kind,k,n,m,seeds,mode,steps,eta,wd=job
    cfg=policy(mode,eta,wd)
    x,y=data(k,n)
    a,w=[np.stack(z) for z in zip(*(initial(k,n,m,seed,kind,eta) for seed in seeds))]
    oa,ow=Stepper(a,cfg),Stepper(w,cfg)
    out=[]
    switches=np.zeros(len(seeds),dtype=int)
    last=np.zeros_like(switches)
    first=np.full_like(switches,-1)
    last_bad=first.copy()
    previous=None
    for t in range(steps+1):
        pre=x@a
        gates=pre>0
        h=np.maximum(0,pre)
        z=h@w
        # Strict error test at every update. The stable cross-entropy is only needed on the grid.
        yscore=(z*y).sum(-1)
        good=(yscore==z.max(-1))&((z==yscore[:,:,None]).sum(-1)==1)
        correct=good.all(1)
        first[(first==-1)&correct]=t
        last_bad[~correct]=t
        if previous is not None:
            changed=(gates!=previous).sum((1,2))
            switches+=changed
            last[changed>0]=t
        previous=gates
        if t in TIMES or t==steps:
            ce,bad,margin=scores(z,y)
            if not np.array_equal(bad==0,correct):
                raise ValueError('strict error mismatch')
            for i,seed in enumerate(seeds):
                out.append(dict(kind=kind,k=k,n=n,width=m,seed=seed,mode=mode,t=t,**cfg,
                     ce=ce[i],errors=bad[i],margin=margin[i],first=first[i],last_bad=last_bad[i],
                     switches=switches[i],last_switch=last[i],**geometry(h[i],w[i],k,n)))
        if t==steps:
            break
        p=np.exp(z-z.max(-1,keepdims=True))
        p/=p.sum(-1,keepdims=True)
        g=p-y
        # Replace the target residual by minus the wrong-class sum to avoid cancellation.
        g[:,y.astype(bool)]=0.
        g[:,y.astype(bool)]=-g.sum(-1)
        g/=len(y)
        gw=h.transpose(0,2,1)@g
        ga=x.T@((g@w.transpose(0,2,1))*gates)
        oa.update(a,ga,t+1)
        ow.update(w,gw,t+1)
    assert np.isfinite(a).all() and np.isfinite(w).all()
    return out

def jobs(suite):
    if suite=='fan':
        for width in (6,12,24):
            for mode in MODES:
                for seed in (0,64):
                    yield ('fan',3,2,width,range(seed,seed+64),mode,20000,.02,.05)
    elif suite=='event':
        for k,n in ((3,2),(4,3),(4,6)):
            for kind,m in [('equal',k),('equal',2*k),('unequal',2*k),('all_on',k)]:
                for mode in MODES:
                    yield (kind,k,n,m,range(1000,1004),mode,20000,.02,.05)
    else:
        raise ValueError(suite)

def run(suite,workers):
    todo=list(jobs(suite))
    out=[]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for i,records in enumerate(pool.map(batch_run,todo),1):
            out.extend(records)
            if i%5==0:
                print(suite,i,'/',len(todo),flush=True)
    save(OUT/(suite+'.csv'),out)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('suites',nargs='+',choices=['event','fan'])
    p.add_argument('--workers',type=int,default=4)
    args=p.parse_args()
    for suite in args.suites:
        run(suite,args.workers)
