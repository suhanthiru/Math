"""Projected coordinate search over a smaller graph of fibers."""
import sys,ctypes as ct,numpy as np,time
from pathlib import Path
from collections import Counter
sys.path.insert(0,'.')
from verify_t8 import R,PARTIES
from encode import vertices
values=[s for s,k in R for _ in range(2*k)]
def ids(sel):
    q=Counter(values[i] for i in sel)
    side=[(sum(1<<PARTIES.index(t) for t in s),w) for s,w in q.items()]
    U=[]
    for y in vertices(side,'unit'):
        r=0;b=0
        for a,w in zip(y,q.values(),strict=True):
            r|=((1<<a)-1)<<b
            b+=w
        U.append(r)
    return np.array(sorted(U),np.uint64)
def ptr(a):
    assert a.flags.c_contiguous
    return ct.c_void_p(a.ctypes.data)
def dataset(tag='chain2_0'):
    with np.load('tmp/cx_'+tag+'.npz') as t:
        sel=t['sel'];E=t['E'];Y=t['Y'];bad=t['bad']
    X=ids(sel)
    old=np.searchsorted(X,Y).astype(np.int32)
    assert np.array_equal(X[old],Y)
    with np.load('tmp/cd_'+tag+'.npz') as t:
        D=t['D'];A=t['U']
    return X,E,old.astype(np.int32),A,D,bad
def pack(ok):
    r=np.zeros((*ok.shape[:-1],(ok.shape[-1]+63)//64),np.uint64)
    u=np.packbits(ok,axis=-1,bitorder='little')
    r.view(np.uint8)[...,:u.shape[-1]]=u
    return r
def build(tag='chain2_0',seed=775,phase=0,time_limit=250):
    t0=time.monotonic()
    X,E,old,A,D,bad=dataset(tag);n=len(old);m=len(X);w=(m+63)//64
    print('build',tag,n,m,len(E),len(A),len(bad),time.monotonic()-t0,flush=True)
    if m>7000:return
    ball=np.bitwise_count(A[:,None]^X)
    filters=pack(ball[:,None,:]<=np.arange(int(ball.max())+1)[None,:,None])
    par=pack(np.bitwise_count(X)&1==np.arange(2)[:,None])
    D=np.minimum(D,filters.shape[1]-1).astype(np.uint8).T.copy()
    Z=np.empty(n,np.int32)
    labels=np.bitwise_count(X[:,None]^X)
    neigh=pack(labels[None,:,:]<=np.arange(7)[:,None,None])
    dom=np.empty((n,w),np.uint64)
    stats=np.zeros(20,np.int32)
    lib=ct.CDLL(str(Path('tmp/mini.dll').resolve()))
    rc=lib.minisolve(n,m,w,len(E),ptr(E),len(A),filters.shape[1],ptr(D),ptr(filters),ptr(par),ptr(neigh),ptr(X),ptr(old),ptr(dom),ptr(Z),seed,phase,time_limit,ptr(stats))
    print('rc',rc,'stats',stats[:8].tolist(),'time',time.monotonic()-t0,flush=True)
    print('domain inventory',np.percentile(np.bitwise_count(dom).sum(1),[0,5,20,50,80,95,100]),flush=True)
    if rc==0:np.savez('tmp/md_'+tag+'.npz',dom=dom)
    if rc==1:
        x,y,d=E.T
        assert Z.min()>=0
        v=X[Z]
        print('diff',np.count_nonzero(Z!=old),'bad',np.count_nonzero(np.bitwise_count(v[x]^v[y])>d),flush=True)
        np.save('tmp/ms_'+tag+'.npy',v)
if __name__=='__main__':build(sys.argv[1],*map(int,sys.argv[2:]))
