from guidepins import *
import hugewave as ww
def run(prior='chain2',name='ff1',seed=12811,cap=21,effort=3,hint=7000,mode=0,keep=0,seconds=55,passes=4):
    a=Full(32)
    Z=np.load('tmp/'+prior+'.npy')
    X,A,B,idx=extra(a)
    labels0=labels(a,B)
    print('from',prior,'forced',len(A),'mismatches',np.count_nonzero(Z[idx]!=labels0),a.now(),flush=True)
    if keep:
        w=np.load('tmp/'+prior+'errors.npz')['masks']
        d=np.full(len(X),90,np.uint8)
        for t in w:d=np.minimum(d,np.bitwise_count(a.keys^t))
        q=np.flatnonzero(d<=keep).astype(np.int32)
        print('crop',len(q),flush=True)
        mx=np.full(len(X),18,np.int32)
        r=lib.reduce_extra(a.N,a.m,a.K,a.stride,ptr(a.A),ptr(a.dx),len(A),ptr(X),ptr(a.P),ptr(A),ptr(B),ptr(a.C),ptr(a.D),50000,ptr(mx),ptr(q),len(q))
        assert r>=0
        print('reduced',r,a.now(),flush=True)
        del q,mx,d
    a.C[idx]=1;a.D[idx,0]=labels0
    del X,A,B
    other=ct.CDLL(str(Path('tmp/follow.dll').resolve()))
    ww.libh=other
    bigwalk.walk=other
    # C and D may be updated in place since only the saved histories matter.
    N=a.N
    order=np.argsort(a.C+np.random.default_rng(seed).random(N)).astype(np.int32)
    stats=np.zeros(8,np.int32)
    U=np.full(N,-1,np.int32)
    r=other.attempt(N,a.m,a.K,a.stride,ptr(a.A),ptr(a.dx),ptr(a.dy),len(a.E),ptr(a.E),ptr(a.C),ptr(a.D),ptr(a.P),ptr(a.idx),ptr(a.rev),a.nall,ptr(a.yoff),ptr(a.ystep),ptr(order),cap,mode,seed,ptr(U),ptr(Z),hint,effort,0,ptr(stats))
    print('attempt',r,'stats',stats.tolist()[:4],'changes',np.count_nonzero(U!=Z),a.now(),flush=True)
    if r:return
    np.save('tmp/'+name+'.npy',U)
    a.reset()
    if U.min()>=0 and not a.quality(U):a.done(U);return
    if not seconds:return
    best=1000000
    for i in range(passes):
        U,r=a.improve(U,seed=seed+21+1911*i,mode=[1,0,1,3,0,1][i%6],seconds=seconds)
        if r<best:best=r;np.save('tmp/'+name+'_best.npy',U)
        if not r:a.done(U);return
    print('finished',name,best,a.now(),flush=True)
if __name__=='__main__':run(*sys.argv[1:3],*map(int,sys.argv[3:]))
