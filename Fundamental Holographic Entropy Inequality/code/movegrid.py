"""Heuristic repairs of partially split box maps. See boxcheck.py for verification."""
from gridsolve import *
from boxcheck import choice
from move import mv
def near(q,L,R,n,X,E,steps,tag,seed,mode=0):
    N=len(X);t=time.monotonic()
    Y,C,D,B,P=lists(n,L,R,X,steps,True)
    base=np.argsort(C,kind='stable').astype(np.int32)
    stats=np.zeros(8,np.int32)
    Z=np.empty(N,np.int32)
    def initial(c,d,o,mode,lim):
        return libgrid.initial(N,len(Y),len(E),ptr(E),ptr(c),ptr(d),ptr(B),ptr(o),ptr(Z),
                   seed,lim,mode,ptr(stats))
    rc=initial(C,D,base,-1,18)
    print(tag,'prune',rc,int(C.sum()),int(C.max()),round(time.monotonic()-t,2),flush=True)
    if rc:return
    order=np.argsort(C+np.random.default_rng(seed).random(N)).astype(np.int32)
    c=C.copy();d=D.copy()
    rc=initial(c,d,order,mode,7)
    del c,d
    print(tag,'initial',rc,stats[:3].tolist(),round(time.monotonic()-t,2),flush=True)
    if rc:return
    for j in [1,0,3]:
        out=np.empty(N,np.int32)
        r=libgrid.improve(N,len(Y),len(E),ptr(E),ptr(C),ptr(D),ptr(B),P.shape[1],ptr(P),ptr(Z),ptr(out),seed+13,j,2500000,15,ptr(stats))
        print(tag,'improve',j,r,round(time.monotonic()-t,3),flush=True)
        if r<0:return
        Z=out
        if not r:break
    assert min(Z)>=0
    return np.ascontiguousarray(Y[Z],np.int16)
def repair(q,L,R,n,X,E,V,tag,reps=6):
    t=time.monotonic()
    K=np.zeros(len(X),np.int32)
    keys=grid_id(X,L)
    P=np.searchsorted(keys,grid_id(np.asarray(pins(n,L),np.uint8),L))
    K[P]=1
    assert (V[P]==np.array(pins(n,R))).all()
    b=np.array([j for m,j in R],np.int16)
    J=np.empty(10,np.int32)
    for h in range(reps):
        Z=np.empty_like(V)
        assert V.flags.c_contiguous and E.flags.c_contiguous
        rc=mv.walk_counts(len(X),len(E),len(R),ptr(E),ptr(K),ptr(b),ptr(V),ptr(Z),
                          199+h,h%4,2000000,12,ptr(J))
        print(tag,'move',h,rc,J[:7].tolist(),'s',round(time.monotonic()-t,2),flush=True)
        if rc<0:break
        assert ((0<=Z)&(Z<=b)).all()
        V=Z
        np.save(f'tmp/count_{tag}.npy',V.astype(np.uint8))
        if rc==0:return V
def process(tag,seed,mode):
    q=hipvec('F7');n,L,R=terms(q)
    step,groups=choice(q,tag);t=time.monotonic()
    X,E=box(L,step,groups)
    p=Path(f'tmp/count_{tag}.npy')
    if not p.exists():V=near(q,L,R,n,X,E,step,tag,seed,mode)
    else:V=np.load(p).astype(np.int16)
    if V is not None:
        y=repair(q,L,R,n,X,E,V,tag)
        if y is not None:
            print(tag,'solution',len(X),len(E),'s',round(time.monotonic()-t,2),flush=True)
            np.savez(f'tmp/grid_{tag}.npz',X=X,Z=y,k=1,q=q,steps=step,groups=groups)
            return True
if __name__=='__main__':
    for k in sys.argv[1:]:
        name,s,d=k.split(',')
        if Path(f'tmp/grid_{name}.npz').exists():continue
        process(name,int(s),int(d))
