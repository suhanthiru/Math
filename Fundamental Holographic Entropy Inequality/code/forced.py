from guidepins import *
flib=ct.CDLL(str(Path("tmp/forced.dll").resolve()))
def run(prior='chain2',tag='fr1',radius=3,cut=10,cap=20,effort=3,seconds=60,passes=3):
    a=Full(32)
    X,A,B,idx=extra(a)
    Z=np.load('tmp/'+prior+'.npy')
    assert Z.min()>=0
    Z0=Z.copy()
    a.C[idx]=1;a.D[idx,0]=labels(a,B)
    if radius:
        f=np.load('tmp/chain2errors.npz')
        d=np.full(len(X),99,np.uint8)
        for t in f['masks']:d=np.minimum(d,np.bitwise_count(a.keys^t))
        q=np.flatnonzero(d<=radius).astype(np.int32)
        mx=np.full(len(X),2*cut,np.int32)
        print('consider',len(q),a.now(),flush=True)
        r=lib.reduce_extra(a.N,a.m,a.K,a.stride,ptr(a.A),ptr(a.dx),len(A),ptr(X),ptr(a.P),ptr(A),ptr(B),ptr(a.C),ptr(a.D),50000,ptr(mx),ptr(q),len(q))
        assert r>=0;print('extra',r,a.now(),flush=True)
    del X,A,B
    stats=np.zeros(9,np.int32)
    if cap:
        r=flib.propagate_only(a.N,a.m,a.K,a.stride,ptr(a.A),ptr(a.dx),ptr(a.dy),len(a.E),ptr(a.E),ptr(a.C),ptr(a.D),ptr(a.P),ptr(a.idx),ptr(a.rev),a.nall,ptr(a.yoff),ptr(a.ystep),ptr(Z),cap,effort,ptr(stats))
        assert not r
    else:Z[a.C==1]=a.D[a.C==1,0]
    changed=np.flatnonzero(Z!=Z0)
    print('done',stats.tolist(),'changed',len(changed),changed[:30].tolist(),a.now(),flush=True)
    np.save('tmp/'+tag+'_start.npy',Z)
    if len(changed)<100000 and not a.quality(Z):a.done(Z);return
    best=1000000
    for i in range(passes):
        Z,r=a.improve(Z,seed=311+i*7781,mode=[1,0,1,3][i%4],seconds=seconds)
        if r<best:best=r;np.save('tmp/'+tag+'_best.npy',Z)
        if not r:a.done(Z);return
if __name__=='__main__':run(*sys.argv[1:3],*map(int,sys.argv[3:]))
