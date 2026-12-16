from gridsolve import *
from boxcheck import choice
pairswap=ct.CDLL(str(Path('tmp/pairswap.dll').resolve()))
def run(tag):
    q=hipvec('F7');n,L,R=terms(q)
    step,groups=choice(q,tag)
    X,E=box(L,step,groups)
    V=np.load(f'tmp/count_{tag}.npy').astype(np.int16)
    t=time.monotonic()
    H=np.searchsorted(grid_id(X,L),grid_id(np.asarray(pins(n,L),np.uint8),L))
    K=np.zeros(len(X),np.int32);K[H]=1
    Y=packed(R,V)[:,0].copy()
    def tocount():
        i=0;A=np.empty((len(Y),len(R)),np.uint8)
        for j,(m,b) in enumerate(R):
            A[:,j]=np.bitwise_count(Y&(((1<<b)-1)<<i))
            i+=b
        return A
    for j,cap in enumerate([1024,8192,100000,800000,800000]):
        stats=np.zeros(12,np.int32)
        r=pairswap.pairswap(len(X),len(E),ptr(E),ptr(Y),ptr(K),640+j,cap,j%2,28,ptr(stats))
        print(tag,cap,r,stats[:6].tolist(),round(time.monotonic()-t,2),flush=True)
        if r<0:break
        Z=tocount()
        Y=packed(R,Z)[:,0].copy()
        assert (Z[H]==np.asarray(pins(n,R))).all()
        a,b,h=E.T
        num=(np.bitwise_count(Y[a]^Y[b])>h).sum()
        print('sorted',int(num),flush=True)
        if num==0:
            np.savez(f'tmp/grid_{tag}.npz',X=X,Z=Z,k=1,q=q,steps=step,groups=groups)
            print('success',tag,flush=True)
            return True
        np.save(f'tmp/pair_{tag}.npy',Z)
if __name__=='__main__':
    for tag in sys.argv[1:]:
        if not Path(f'tmp/grid_{tag}.npz').exists():run(tag)
