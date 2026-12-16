"""Recover maps from near-solutions using unrestricted output updates."""
from movegrid import *
from hipgrid import spec,save

def run(tag,seed=107):
    v,k,n,L,R,step,groups=spec(tag)
    if tag=='V7p2':
        for i,(m,a) in enumerate(L):
            if m in (110,118):step[i]=1
        groups=step
    X,E=box(L,step,groups)
    t=time.monotonic()
    keys=grid_id(X,L)
    pin=np.searchsorted(keys,grid_id(np.asarray(pins(n,L),np.uint8),L))
    for i in range(9):
        Y=near(v,L,R,n,X,E,step,tag,seed+213*i,i%4)
        if Y is None:break
        if any((Y[pin]!=np.asarray(pins(n,R))).flat):raise ValueError('pins')
        W=repair(v,L,R,n,X,E,Y,tag,reps=5)
        if W is not None:
            np.savez(f'tmp/grid_{tag}.npz',X=X,Z=W,k=k,q=v,steps=step,groups=groups)
            print('solved',tag,len(X),len(E),time.monotonic()-t,flush=True)
            save(tag)
            return True
        if time.monotonic()-t>450:break
if __name__=='__main__':
    for tag in sys.argv[1:]:
        if not Path(f'certificates/{tag}.bits.gz').exists():run(tag)
