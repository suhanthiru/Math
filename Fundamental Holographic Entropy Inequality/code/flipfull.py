"""Try two-slot component flips, independently of the folded output domain."""
from full8 import *
import flips
def run(prior='chain2',seed=354,bound=300000,seconds=100):
    a=Full(32)
    a.C=a.D=a.dy=a.Y=None
    z=np.load('tmp/'+prior+'.npy')
    v=a.P[z].copy() if z.ndim==1 else z
    assert z.min()>=0
    pins=v[np.argmin(a.dx,axis=0)]
    stats=np.zeros(6,np.int32)
    r=flips.fl.components(a.N,len(a.E),ptr(a.E),len(pins),ptr(pins),ptr(a.dx),ptr(v),100,seed,bound,10,seconds,ptr(stats))
    print('flips',r,stats.tolist(),a.now(),flush=True)
    assert r>=0 and flips.check(v,a.E,a.dx)==r
    if r<stats[0]:np.save('tmp/flipfull_'+prior+'.npy',v)
    if not r:flips.save(v,'T8','full',a.steps)
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
