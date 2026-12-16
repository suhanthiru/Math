"""Heuristic separation over the continuous Gram domains for a sampled dual.
A detected positive residual can invalidate a proposed dual or generate a row.
Failure to see a violation in this search never certifies a global maximum.
"""
import argparse,sys,time
from differential import *
from atoms import read_old
from support import canonical,load
from multiplier import append_blocks,extract
from numpy.polynomial import Chebyshev
from numpy.polynomial.chebyshev import chebmul
from condition import basis_to_orig,equilibrate

def recover(opt):
    K=Kernel(opt.d1,opt.d2)
    tmp=BASE/'scratch'
    xs,w=load(tmp/(opt.data+'.npz'))
    with np.load(tmp/(opt.name+'-state.npz')) as q:
        f=q['F'];Y=q['y'];x=q['x'];s=q['s'];k=int(q['k'])
        print('stored k',k,'N',x[0],'dual',f[0])
    p=simple(0.)
    if opt.cut:p+=simple(Y[-1]/opt.cut)
    if opt.edge>=0:
        A,bks,meta=append_blocks(K,xs,w,opt.edge,False)
        if K.n+A.shape[1]+int(bool(opt.cut))!=len(Y):
            raise ValueError('additional columns not included in the separator')
        t=Polynomial([0,1])
        for kind,M in extract(Y,bks,meta):
            C=Polynomial([0.])
            P=[Chebyshev.basis(i,domain=[-1.,.5]).convert(kind=Polynomial) for i in range(len(M))]
            for i,u in enumerate(P):
                for j,v in enumerate(P):
                    C+=M[i,j]*u*v
            if kind&1:C*=1+t
            if kind&2:C*=1-2*t
            p+=C
    if opt.edge<0 and K.n+int(bool(opt.cut))!=len(Y):
        raise ValueError('additional columns not included in the separator')
    return Dual(K,f[:K.n],h=p),xs,w,x,s
def proj(k,A,sweeps=12):
    iu=np.triu_indices(k,1)
    X=np.clip(A,-1.,.5)
    G=grams(k,X)
    bad=np.linalg.eigvalsh(G)[:,0]<0
    if not bad.any():return X
    G=grams(k,A[bad])
    S=np.zeros_like(G)
    for _ in range(sweeps):
        H=G-S
        e,V=np.linalg.eigh(H)
        Q=(V*np.maximum(e[:,None,:],0.))@V.swapaxes(1,2)
        S=Q-H
        G=grams(k,np.clip(Q[:,iu[0],iu[1]],-1.,.5))
    lo=np.linalg.eigvalsh(G)[:,0]
    X[bad]=G[:,iu[0],iu[1]]/(1.+np.maximum(0.,-lo)+2.e-13)[:,None]
    return X

def improve(du,k,X,steps,threads=2):
    f,g=du.eval(k,X,threads)
    alpha=.04/np.maximum(1.e-14,np.linalg.norm(g,axis=1))
    for j in range(steps):
        Y=proj(k,X+alpha[:,None]*g,sweeps=10+j//4)
        v,p=du.eval(k,Y,threads)
        dx=Y-X
        a=(dx*dx).sum(axis=1)
        b=abs((dx*(p-g)).sum(axis=1))
        accept=v>f
        new=np.clip(a/np.maximum(b,1.e-30),.35*alpha,3*alpha)
        alpha=np.where(accept,new,.22*alpha)
        X[accept]=Y[accept];f[accept]=v[accept];g[accept]=p[accept]
    return X,f
def diverse(X,v,count,dec=4):
    ix=np.argsort(-v)
    _,sel=np.unique(np.round(canonical({1:2,3:3,6:4}[X.shape[1]],X)[ix],dec),axis=0,return_index=True)
    return ix[np.sort(sel)[:count]]
def random(k,n,seed):
    rng=np.random.default_rng(seed)
    A=rng.uniform(-1.,.5,(n,math.comb(k,2)))
    A[rng.random(A.shape)<rng.uniform(0,.8,(n,1))]=.5
    return proj(k,A,20)
def scores(du,k,X,threads):
    h=local(k,X,du.h)
    xs=[[],[],[],[]];xs[k-1]=X
    for s,sl,M in du.K.panels(xs,threads=threads):
        h[sl]+=np.einsum('ij,j->i',M,du.F)
    return h
def pairmax(du):
    d=du.K.d2
    t=np.cos((np.arange(d+1)+.5)*np.pi/(d+1))
    X=(.75*t-.25)[:,None]
    v=scores(du,2,X,1)
    P=Chebyshev.fit(X[:,0],v,d,domain=[-1,.5])
    r=P.deriv().roots()
    t=np.r_[[-1,.5],r.real[(abs(r.imag)<1.e-9)&(r.real>=-1)&(r.real<=.5)]]
    X=t[:,None]
    return X,scores(du,2,X,1)
def run(opt):
    t0=time.monotonic();du,xs,w,x,s=recover(opt)
    m=offsets(xs)
    saved={}
    for k in [2,3,4]:
        if k==2:Y,y=pairmax(du)
        else:
            X=xs[k-1]
            a,b=m[k-1:k+1]
            ids=np.argsort(-x[a:b])[:opt.count]
            v=scores(du,k,X[ids],opt.threads)
            print('in-sample k',k,'max',v.max(),'residual norm',np.linalg.norm(v+s[a:b][ids]),flush=True)
            pools=[random(k,opt.random,k+431267)]
            if opt.holdout:
                for Z,wt in [published(),read_old(16)]:
                    pools.append(Z[k-1])
            init=np.concatenate(pools)
            u=scores(du,k,init,opt.threads)
            print('test k',k,'n',len(init),'max',u.max(),'positive',sum(u>1.e-9),'time',time.monotonic()-t0,flush=True)
            X0=np.vstack((X[ids],init[diverse(init,u,opt.count)]))
            Y,y=improve(du,k,X0,opt.steps,opt.threads)
        best=diverse(Y,y,opt.count,5)
        C=Y[best]
        val=scores(du,k,C,opt.threads)
        print('best',k,'max',val.max(),'positive',sum(val>1.e-9),'where',C[val.argmax()],'elapsed',round(time.monotonic()-t0,1),flush=True)
        print('forward difference',abs(val-y[best]).max())
        saved[f'x{k}']=C;saved[f'v{k}']=val
    np.savez(BASE/'scratch'/(opt.name+'-out.npz'),**saved)
def parser():
    p=argparse.ArgumentParser()
    for k,t in [('d1',int),('d2',int),('name',str)]:p.add_argument(k,type=t)
    for k,d in dict(edge=-1,cut=100.,data='small',steps=32,count=240,threads=2,random=4800).items():p.add_argument('--'+k,type=type(d),default=d)
    p.add_argument('--holdout',action='store_true')
    return p
if __name__=='__main__':run(parser().parse_args())
