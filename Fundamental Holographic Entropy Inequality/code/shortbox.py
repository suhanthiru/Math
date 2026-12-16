"""Smaller working set variant of the search for the rank-complete candidate."""
import bigwalk,bigmap
from bigwalk import *
bigwalk.walk=bigmap.library=ct.CDLL(str(Path('tmp/shortbox.dll').resolve()))
class Short(Solve):
    def __init__(self,t,K=48,cap=11):
        self.cache=Path('tmp/short_'+t.replace(':','_')+'_'+str(K)+'_'+str(cap)+'.npz')
        if not self.cache.exists():
            super().__init__(t,K)
            print('starting prune',self.now(),flush=True)
            if not self.force(cap):raise RuntimeError('pruned')
            for start in range(0,self.N,15000):
                D=self.D[start:start+15000];C=self.C[start:start+15000]
                D[(np.arange(K)>=C[:,None])|(C[:,None]>K)]=0
            print('saving cache',self.cache,self.now(),flush=True)
            np.savez(self.cache,**{k:v for k,v in self.__dict__.items() if isinstance(v,np.ndarray)})
        else:
            self.t=time.monotonic()
            self.v=load(t);self.tag=t;self.name='big_'+t.replace(':','_')
            self.K=K;self.k=2
            _,self.L,self.R=terms(self.v,2)
            self.steps=[a for m,a in self.L];self.groups=[0]*len(self.L)
            with np.load(self.cache) as f:
                for key in f.files:setattr(self,key,f[key])
            self.N=len(self.X);self.m=len(self.Y);self.nall=len(self.rev);self.stride=self.A.shape[1]
            assert self.D.shape==(self.N,self.K) and self.C.min()>0
            print('loaded',self.cache,self.N,self.m,self.now(),flush=True)

def run(t,K=48,rounds=2,start=0,dur=55,cap=11):
    a=Short(t,K,cap)
    near=Path(f'tmp/near_lift_{t.replace(":","_")}.npz')
    prior=10000000
    for j in range(start,start+rounds):
        name=Path('tmp/'+a.name+f'_short{K}_{j}.npy')
        seed=313+j*311
        if name.exists():
            Z=np.load(name)
            print('seed',j,flush=True);a.quality(Z)
        else:
            Z=a.force(min(5,cap),seed,j%4)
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
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
