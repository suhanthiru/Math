from nearfull import *
ch=ct.CDLL(str(Path('tmp/chain.dll').resolve()))
def repair(a,Z,seed=523,mode=1,bound=48,effort=600,duration=90):
    stats=np.zeros(10,np.int32)
    rc=ch.repair(a.N,a.m,a.K,a.stride,ptr(a.A),ptr(a.dx),ptr(a.dy),len(a.E),ptr(a.E),ptr(a.C),ptr(a.D),ptr(a.P),ptr(a.idx),ptr(a.rev),a.nall,ptr(a.yoff),ptr(a.ystep),ptr(Z),seed,mode,bound,effort,duration,ptr(stats))
    print('res',rc,'stats',stats[:3].tolist(),a.now(),flush=True)
    assert rc>=0 and (Z>=0).all() and a.quality(Z)==rc
    return rc
def run(tag='chain1',prior=first,rounds=2,effort=650,duration=90,bound=50,K=32,variant=0):
    a=Full(K,variant=variant)
    Z=np.load('tmp/'+prior+'.npy')
    assert Z.shape==(a.N,) and Z.min()>=0 and Z.max()<a.m
    for i in range(rounds):
        r=repair(a,Z,187+i*719,i%2^1,bound,effort,duration)
        np.save('tmp/'+tag+'.npy',Z)
        if not r:a.done(Z);return
if __name__=='__main__':run(*sys.argv[1:3],*map(int,sys.argv[3:]))
