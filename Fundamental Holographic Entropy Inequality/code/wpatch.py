from patchgrid import *
from hsearch import save
from rank import flowcut
class FastSAT(GridSAT):
    def __init__(self,n,L,R,X,E,V,step,radius=2,backend='g4',precheck=True):
        self.step=step;self.X=X;self.E=E;self.r=radius
        self.L=L;self.R=R;self.n=n;self.t=time.monotonic()
        keys=grid_id(X,L)
        self.D={int(k):i for i,k in enumerate(keys)}
        self.keys=keys
        self.delta=np.cumprod([1]+[a+1 for m,a in L][:-1]).tolist()
        P=packed(R,V)
        A,B,H=E.T
        bad=np.zeros(len(A),bool)
        for i in range(0,len(A),50000):
            h=slice(i,i+50000)
            bad[h]=np.bitwise_count(P[A[h]]^P[B[h]]).sum(1)>H[h]
        self.bad=E[bad]
        self.V=V
        Y=output_labels(R)
        self.Y=Y[(Y.sum(1)%2)==0]
        self.P=np.ascontiguousarray(packed(R,self.Y))
        by={bytes(z):i for i,z in enumerate(self.P)}
        self.old=[by[bytes(z)] for z in P]
        self.M=sets(n,R,self.Y)
        self.pins=set(np.searchsorted(keys,grid_id(np.asarray(pins(n,L),np.uint8),L)).tolist())
        self.m=len(self.Y)
        self.all=(1<<self.m)-1
        self.dist=lru_cache(maxsize=30000)(self.ball)
        self.par=[self.all,0]
        self.bound=lru_cache(maxsize=120000)(self._bound)
        self.s=Solver(name=backend)
        self.s.add_clause([1]);self.k=1
        self.free={};self.shell={};self.hints=[]
        self.pre=precheck
        self.domains=lru_cache(maxsize=40000)(self._domain)
        self.union=lru_cache(maxsize=20000)(self._union)
        print('bad',len(self.bad),'radius',self.r,'init',round(time.monotonic()-self.t,2),flush=True)
    def ball(self,z,d):
        m=np.bitwise_count(self.P^self.P[z])
        a=m[:,0].copy()
        for b in m[:,1:].T:a+=b
        return int.from_bytes(np.packbits(a<=d,bitorder='little').tobytes(),'little')
def run(tag,radii=(2,4)):
    tag='lift_'+tag.replace(':','_')
    T=np.load(f'tmp/near_{tag}.npz')
    v=T['q'].tolist();k=int(T['k'])
    n,L,R=terms(v,k)
    step=T['steps'].tolist();groups=T['groups'].tolist()
    X,E=box(L,step,groups)
    assert (X==T['X']).all()
    V=T['Z']
    for r in radii:
        s=FastSAT(n,L,R,X,E,V,step,r)
        z=s.solve(88,26000);s.close()
        if z is not None:
            np.savez(f'tmp/grid_{tag}.npz',X=X,Z=z,k=k,q=v,steps=step,groups=groups)
            print('success',tag,flush=True)
            if tag=='lift_W8_equal':
                from wfull import extend
                extend()
            else:save(v,tag)
            return True
        del s
if __name__=='__main__':
    for name in sys.argv[1:]:
        print(name,flush=True)
        run(name)
