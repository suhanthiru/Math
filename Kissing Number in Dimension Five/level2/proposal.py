"""Mass-aware separation for the semi-infinite problem.
Retain a mix of high-value local moves, points from other public tables,
and random violations, optionally thinning the old rows according to mass.
"""
from separate import *
from exchange import dyadic
from exact import pack
from support import save
def uniqueids(k,old,new,score,n,dec):
    if not len(new) or n<=0:return np.array([],int)
    o=canonical(k,old)
    Y=canonical(k,new)
    ids=np.argsort(-score)
    q=np.vstack((o,Y[ids]))
    _,first=np.unique(np.round(q,dec),axis=0,return_index=True)
    first=np.sort(first[first>=len(o)]-len(o))
    return ids[first[:n]]
def generate(opt):
    start=time.monotonic()
    K,xs,w,x,s=recover(opt)
    orig=offsets(xs)
    # Use only the weights and rows from the loaded checkpoint.
    old=([xs[0]],[w[:1]])
    index=[np.arange(1)]
    vals=[x[:1]*0.]
    evals={}
    saved={}
    def show(*v):print(*v,'elapsed',round(time.monotonic()-start,1),flush=True)
    rng=np.random.default_rng(opt.seed)
    for k in (2,3,4):
        X=xs[k-1];a,b=orig[k-1:k+1]
        full=x[a:b]
        weights=w[a:b]
        keep=opt.keep if k==4 and opt.keep>0 else len(X)
        # Preserve the calibration rows during a warm start.
        if keep>=len(X):ix=np.arange(len(X))
        else:
            orig_pos=np.flatnonzero(weights>0)
            orig_zero=np.flatnonzero(weights==0)
            new_sel=orig_zero[np.argsort(-full[orig_zero])[:max(0,keep-len(orig_pos))]]
            ix=np.sort(np.concatenate([orig_pos,new_sel]))
        active=X[ix];used=[]
        def append(Y,v,count,priority=None,dec=4):
            nonlocal active
            valid=np.flatnonzero(v>opt.floor)
            if not len(valid):return
            score=v if priority is None else priority
            ids=uniqueids(k,active,Y[valid],score[valid],count,dec)
            ids=valid[ids]
            if not len(ids):return
            active=np.vstack((active,dyadic(k,Y[ids])))
            used.append(v[ids])
        if k==2:
            Y,v=pairmax(K)
            append(Y,v,len(Y),dec=7)
            show('pair max',max(v),'size',len(active))
        else:
            lim=opt.count if k==4 else opt.tri
            moves=int(.44*lim)
            ids=np.argsort(-full)[:min(2*moves,len(X))]
            f,g=K.eval(k,X[ids],opt.threads)
            unit=g/np.maximum(np.linalg.norm(g,axis=1)[:,None],1.e-20)
            z=X[ids];v=f.copy();loc=z.copy()
            for alpha in [opt.scale,opt.scale*5.]:
                cand=proj(k,z+alpha*unit,sweeps=14)
                u=scores(K,k,cand,opt.threads)
                yes=u>v
                loc[yes]=cand[yes];v[yes]=u[yes]
            append(loc,v,moves,v*np.sqrt(full[ids]),dec=5)
            show('at active sites',k,'positive',sum(v>opt.floor),'max',v.max(),
                'mass-weighted sum of positive',full[ids]@np.maximum(0.,v),'added',len(active)-len(ix))
            pools=[random(k,opt.random,opt.seed+k)]
            masses=[np.full(opt.random,.15*np.median(full))]
            if opt.holdout:
                for q,dist in (published(),read_old(16)):
                    u1,u2=offsets(q)[k-1:k+1]
                    pools.append(q[k-1])
                    masses.append(dist[u1:u2])
            Y=np.concatenate(pools)
            W=np.concatenate(masses)
            v=scores(K,k,Y,opt.threads)
            show('holdout',k,len(v),'positive',sum(v>opt.floor),'max',max(v),'min',min(v))
            p=lim-(len(active)-len(ix))
            append(Y,v,int(.48*p),v*W**.45,dec=4)
            append(Y,v,int(.28*p),dec=3)
            j=diverse(Y,v,min(220,opt.count//25+6),3)
            Z,a1=improve(K,k,Y[j].copy(),opt.steps,opt.threads)
            append(Z,a1,len(j),dec=5)
            append(Y,v,lim-(len(active)-len(ix)),v**2*rng.random(len(v)),dec=5)
            show('enhanced max',a1.max(),'new size',len(active))
            saved[f'x{k}']=Z;saved[f'v{k}']=a1
        n=len(active)-len(ix)
        if k==2:saved['x2']=Y;saved['v2']=v
        old[0].append(active)
        old[1].append(np.r_[weights[ix],np.zeros(n)])
        index.append(np.r_[ix+a,np.full(n,-1,dtype=int)])
        vals.append(np.r_[np.zeros(len(ix)),np.concatenate(used) if n else np.empty(0)])
    w=np.concatenate(old[1])
    pack(old[0],np.ones_like(w))
    show('domains passed. total',len(w))
    tmp=BASE/'scratch'
    save(tmp/(opt.out+'.npz'),old[0],w,origin=np.concatenate(index),violations=np.concatenate(vals))
    np.savez(tmp/(opt.out+'-worst.npz'),**saved)
if __name__=='__main__':
    p=parser()
    p.add_argument('out')
    for k,d in dict(scale=.004,floor=1e-9,keep=0,tri=1650,seed=46271).items():p.add_argument('--'+k,type=type(d),default=d)
    generate(p.parse_args())
