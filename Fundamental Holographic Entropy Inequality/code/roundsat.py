"""Search for lattice-valued contraction maps near the catalogue's fractional seed.
The heuristic changes domains and uses floating-point hints. Only the independent
integer verifier accepts a table."""
from seeds import *
from pysat.solvers import Solver
from threading import Timer
from verify import unpack
import gzip

def load_row(row):
    j=next(k for k in get() if k['row']==row)
    q=j['vector']
    with np.load(f'tmp/seedwork_{row}.npz') as f:
        X,Y,E=f['X'],f['Y'],f['E']
    return q,X,Y,E

def save(row,q,X,Z,E):
    assert loss(E,Z.astype(np.int16)).max()<=0
    n,L,R=terms(q)
    assert (Z>=0).all() and (Z<=np.array([b for m,b in R])).all()
    for a,b in zip(pins(n,L),pins(n,R)):
        j=np.flatnonzero((X==a).all(1))
        assert len(j)==1 and list(Z[j[0]])==list(b)
    meta=dict(vector=q,k=1,steps=[a for m,a in L],groups=[0]*len(L),format='bits-le')
    data=np.packbits(np.column_stack([Z[:,i]>r for i,(m,b) in enumerate(R) for r in range(b)]),bitorder='little',axis=1)
    p=Path('certificates/six');p.mkdir(exist_ok=True)
    (p/f'{row}.bits.gz').write_bytes(gzip.compress(json.dumps(meta,separators=(',',':')).encode()+b'\n'+data.tobytes(),compresslevel=6,mtime=0))

def simple(row,seconds=25,verbose=True):
    t=time.monotonic()
    q,X,Y,E=load_row(row)
    low=np.floor(Y+1e-9).astype(np.int16)
    high=np.ceil(Y-1e-9).astype(np.int16)
    mask=(high!=low)
    Z=np.rint(Y).astype(np.int16)
    nv=int(mask.sum())
    ids=np.zeros(Y.shape,np.int32)
    ids[mask]=np.arange(1,nv+1)
    # A negative literal encodes this choice if it starts rounded upwards.
    # Using explicit phases keeps the literals simple.
    pref=np.where((Z-low)[mask],ids[mask],-ids[mask]).tolist()
    active=np.zeros(len(E),bool)
    left=low.tolist();V=ids.tolist()
    dim=len(left[0])
    cap=nv
    with Solver(name='mc') as sat:
        sat.add_clause([nv,-nv])
        for turn in range(300):
            bad=np.flatnonzero(loss(E,Z)>0)
            if not len(bad):
                save(row,q,X,Z,E)
                if verbose:print('   pass',row,turn,nv,int(active.sum()),round(time.monotonic()-t,2),flush=True)
                return 'SAT'
            assert not active[bad].any()
            active[bad]=1
            for i,j,d in E[bad].tolist():
                a,b=left[i],left[j];u,w=V[i],V[j]
                D=[]
                for r in range(dim):
                    p,h=u[r],w[r]
                    if a[r]!=b[r]:
                        d-=abs(a[r]-b[r])
                        if a[r]<b[r]:p,h=h,p
                        if p:D.append(p)
                        if h:D.append(-h);d+=1
                    elif p and h:
                        cap+=1
                        sat.add_clause([-p,h,cap]);sat.add_clause([p,-h,cap])
                        D.append(cap)
                    elif p or h:D.append(p or h)
                if d<0:return 'local'
                if d<len(D):sat.add_atmost(D,d)
            sat.set_phases(pref)
            limit=seconds-(time.monotonic()-t)
            if limit<0:return 'time'
            timer=Timer(limit,sat.interrupt);timer.start()
            try:ok=sat.solve_limited(expect_interrupt=True)
            finally:timer.cancel()
            if ok is not True:
                if verbose:print('   fail',row,turn,nv,int(active.sum()),round(time.monotonic()-t,2),flush=True)
                return 'UNSAT rounded' if ok is False else 'time'
            Z[:]=low
            Z[mask]+=np.asarray(sat.get_model()[:nv])>0
    return 'limit'

if __name__=='__main__':
    start=time.monotonic()
    for j in get():
        row=j['row']
        if len(sys.argv)>1 and str(row) not in sys.argv[1:]:continue
        if Path(f'certificates/six/{row}.bits.gz').exists():continue
        if not Path(f'tmp/seedwork_{row}.npz').exists():continue
        res=simple(row,verbose=True)
        print(row,res,round(time.monotonic()-start,2),flush=True)
