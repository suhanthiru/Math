"""Integer repair under the rounded-list restriction. Search accelerator."""
from nearseed import *
libsw=ct.CDLL(str(Path('tmp/sparsewalk.dll' if os.name=='nt' else 'tmp/sparsewalk.so').resolve()))
arcbox=ct.CDLL(str(Path('tmp/boxarc.dll' if os.name=='nt' else 'tmp/boxarc.so').resolve()))
def search(P,S,C,D,E,seed=0,mode=0,limit=20,rounds=5,progress=None):
    n=len(C)
    rng=np.random.default_rng(seed)
    order=np.argsort(C+rng.random(n)).astype(np.int32)
    c=C.copy();d=D.copy();out=np.empty(n,np.int32)
    t=time.monotonic()
    stats=np.zeros(10,np.int32)
    assert all(x.flags.c_contiguous and x.dtype==np.int32 for x in (S,C,D,E))
    assert P.flags.c_contiguous and P.dtype==np.uint64
    k=libsw.start_sparse(n,len(E),ptr(E),ptr(c),ptr(S),ptr(d),P.shape[1],ptr(P),ptr(order),ptr(out),seed,mode,6,ptr(stats))
    print('start',k,stats[:3].tolist(),'sec',round(time.monotonic()-t,2),flush=True)
    if k<0:return
    for j in range(rounds):
        z=np.empty_like(out)
        m=[1,0,1,3,2][j%5]
        k=libsw.fix_sparse(n,len(E),ptr(E),ptr(C),ptr(S),ptr(D),P.shape[1],ptr(P),ptr(out),ptr(z),seed+j,m,5000000,limit,ptr(stats))
        print('repair',m,k,stats[:6].tolist(),'s',round(time.monotonic()-t,2),flush=True)
        if k<0:return
        out=z
        if progress is not None:np.save(progress,out)
        if k==0:return out
    return None
def gen(row):
    q,X,Y,E=load_row(row)
    n,L,R=terms(q)
    t=time.monotonic()
    P,S,C,D=lists(R,X,Y,25000000)
    S=np.append(S,np.int32(len(P)))
    u=arcbox.seedbox(len(X),len(E),ptr(E),ptr(P),ptr(S),ptr(C),ptr(D))
    assert u<0
    print(row,'filtered',len(P),int(C.sum()),int(C.max()),round(time.monotonic()-t,2),flush=True)
    E=E[np.argsort(np.minimum(C[E[:,0]],C[E[:,1]]),kind='stable')]
    S=S[:-1]
    rc,num=shrink(P,E,S,C,D)
    assert rc<0
    print(row,'shrunk',int(C.sum()),int(C.max()),round(time.monotonic()-t,2),flush=True)
    ix=(np.repeat(S-np.cumsum(C)+C,C)+np.arange(C.sum())).astype(np.int32)
    Z=P[D[ix]];S=(np.cumsum(C)-C).astype(np.int32)
    np.savez(f'tmp/seedlist_{row}.npz',P=Z,S=S,C=C,E=E)
def run(row,rounds=4):
    if not Path(f'tmp/seedlist_{row}.npz').exists():gen(row)
    q,X,Y,_=load_row(row)
    n,L,R=terms(q)
    with np.load(f'tmp/seedlist_{row}.npz') as f:P,S,C,E=f['P'],f['S'],f['C'],f['E']
    D=np.arange(len(P),dtype=np.int32)
    for seed in range(rounds):
        z=search(P,S,C,D,E,seed=seed,mode=seed%4)
        if z is not None:
            w=decode(P[z],R)
            save(row,q,X,w,E)
            print('ok',row,flush=True)
            return
if __name__=='__main__':run(*map(int,sys.argv[1:]))
