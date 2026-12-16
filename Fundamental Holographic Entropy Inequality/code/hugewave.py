"""Try a doubled table using reversible arc consistency and local search."""
from shortbox import *
libh=ct.CDLL(str(Path('tmp/hugewave.dll').resolve()))
def wave(a,seed=313,mode=0,cap=9,effort=1,skip=1,prior=None,hint=300,tag='huge'):
    C=a.C.copy();D=a.D.copy();N=a.N
    Z=np.empty(N,np.int32);stats=np.zeros(8,np.int32)
    order=np.argsort(a.C+np.random.default_rng(seed).random(N)).astype(np.int32)
    r=libh.attempt(N,a.m,a.K,a.stride,ptr(a.A),ptr(a.dx),ptr(a.dy),len(a.E),ptr(a.E),ptr(C),ptr(D),ptr(a.P),ptr(a.idx),ptr(a.rev),a.nall,ptr(a.yoff),ptr(a.ystep),ptr(order),cap,mode,seed,ptr(Z),ptr(prior) if prior is not None else None,hint,effort,skip,ptr(stats))
    print('attempt',seed,mode,cap,effort,skip,'r',r,'stats',stats[:4].tolist(),a.now(),flush=True)
    assert not r and (Z>=-1).all() and (Z<a.m).all()
    del C,D
    np.save('tmp/'+tag+'.npy',Z)
    a.quality(Z)
    return Z
def main(seed=313,mode=0,cap=9,effort=1,skip=1,dur=45,prior=0,tag='V7p_corner:12'):
    a=Short(tag,48,11)
    bigwalk.walk=libh
    root=tag.replace(':','_')
    name=f'huge_{root}_{seed}_{mode}_{cap}_{effort}_{skip}_{prior}'
    if Path('tmp/'+name+'.npy').is_file():
        Z=np.load('tmp/'+name+'.npy')
        print('previous',name,a.now(),flush=True)
    else:
        U=None
        if prior==1:U=np.load(f'tmp/big_{root}_improved.npy')
        elif prior==6:U=np.load(f'tmp/smallsol_{root}_6.npy')
        elif prior==2:U=np.load(f'tmp/big_{root}_short48_0.npy')
        Z=wave(a,seed,mode,cap,effort,skip,U,300,name)
    if (Z>=0).all() and not a.quality(Z):a.save(Z);return
    if not dur:return
    best=1000000
    for m in [1,0,1,3,0]:
        Z,r=a.improve(Z,seed=seed+21,mode=m,seconds=dur)
        if not r:a.save(Z);return
        if r<best:best=r;np.save('tmp/'+name+'_best.npy',Z)
        elif r>max(best*3,500):break
        seed+=1911
    print('finished',name,best,a.now(),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
