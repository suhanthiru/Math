"""Sparse solving and local search for a two-fold map. Positive proofs are just tables."""
from bigmap import *
walk=ct.CDLL(str(Path('tmp/bigimprove.dll').resolve()))
class Solve(Big):
    def improve(self,Z,seed=991,mode=1,seconds=100):
        out=np.empty_like(Z);stats=np.zeros(8,np.int32)
        order=np.argsort(self.C,kind='stable').astype(np.int32)
        args=(self.N,self.m,self.K,self.stride,ptr(self.A),ptr(self.dx),ptr(self.dy),len(self.E),ptr(self.E),ptr(self.C),ptr(self.D),ptr(self.P),ptr(self.idx),ptr(self.rev),self.nall,ptr(self.yoff),ptr(self.ystep),
              ptr(Z),ptr(out),ptr(order),seed,mode,4500000,seconds,ptr(stats))
        assert Z.shape==(self.N,) and Z.dtype==np.int32 and Z.flags.c_contiguous
        r=walk.descend(*args)
        print('descend',mode,r,stats[:6].tolist(),self.now(),flush=True)
        assert r>=0
        assert out.min()>=0 and out.max()<self.m
        assert self.quality(out)==r
        return out,r
def run(t='V7p_corner:12',K=330,rounds=3,start=0,dur=80):
    a=Solve(t,K)
    if not a.force():return
    near=Path(f'tmp/near_lift_{t.replace(":","_")}.npz')
    prior=1000000
    for j in range(start,start+rounds):
        name=Path('tmp/'+a.name+'_base'+str(j)+'.npy')
        seed=313+j*311
        if name.exists():
            Z=np.load(name)
            print('seed',j,flush=True);a.quality(Z)
        else:
            Z=a.force(7,seed,j%4)
            np.save(name,Z)
        for m in [1,0,3,0,1]:
            Z,r=a.improve(Z,seed=seed+13,mode=m,seconds=dur)
            if not r:a.save(Z);return
            if r<prior:
                prior=r
                np.savez(near,X=a.X,Z=a.Y[Z],q=a.v,k=a.k,steps=a.steps,groups=a.groups,errors=r)
                np.save(f'tmp/{a.name}_improved.npy',Z)
            elif r>max(prior*3,1000):break
            seed+=144
if __name__=='__main__':run(*sys.argv[1:2],*map(int,sys.argv[2:]))
