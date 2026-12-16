from full8 import *
libg=ct.CDLL(str(Path('tmp/grow.dll').resolve()))
def run(prior='chain2',tag='grow1',seed=991,mode=17,cap=24,effort=3,phase=0,bound=170000,duration=125,rounds=1):
    a=Full(32)
    Z0=np.load('tmp/'+prior+'.npy')
    assert Z0.shape==(a.N,) and Z0.min()>=0
    best=1000000
    for i in range(rounds):
        Z=Z0.copy()
        stats=np.zeros(12,np.int32)
        rc=libg.grow(a.N,a.m,a.K,a.stride,ptr(a.A),ptr(a.dx),ptr(a.dy),len(a.E),ptr(a.E),ptr(a.C),ptr(a.D),ptr(a.P),ptr(a.idx),ptr(a.rev),a.nall,ptr(a.yoff),ptr(a.ystep),ptr(Z),seed+i*553,mode^(i%32),cap,effort,phase|((i%2)*2),bound,duration,ptr(stats))
        print('res',i,rc,stats[:6].tolist(),a.now(),flush=True)
        assert rc==0 and Z.min()>=0
        r=a.quality(Z)
        if r<best:
            best=r;np.save('tmp/'+tag+'.npy',Z)
            if not r:a.done(Z);return
        if r<10:Z0=Z
        if i+1<rounds:a.reset()
if __name__=='__main__':run(*sys.argv[1:3],*map(int,sys.argv[3:]))
