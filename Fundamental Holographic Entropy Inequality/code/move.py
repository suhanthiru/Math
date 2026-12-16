from nearseed import *
mv=ct.CDLL(str(Path('tmp/move.dll' if os.name=='nt' else 'tmp/move.so').resolve()))
def go(row=2,rounds=20):
    q,X,Y,E=load_row(row)
    n,L,R=terms(q);b=np.array([j for m,j in R],np.int16)
    with np.load(f'tmp/seedlist_{row}.npz') as f:P=f['P']
    t=time.monotonic()
    z=np.load(f'tmp/focused{row}.npy')
    V=np.ascontiguousarray(decode(P[z],R).astype(np.int16))
    if Path('tmp/move2.npy').exists():V=np.load('tmp/move2.npy')
    K=np.zeros(len(X),np.int32)
    edges=[E]
    for p in pins(n,L):
        d=np.abs(X-np.array(p,dtype=np.int16)).sum(1)
        i=np.flatnonzero(d==0)[0]
        K[i]=1
        edges.append(np.column_stack([np.arange(len(X)),np.full(len(X),i),d]).astype(np.int32))
    E1=np.vstack(edges)
    J=np.empty(10,np.int32)
    for h in range(rounds):
        if Path(f'certificates/six/{row}.bits.gz').exists():return
        F=E1 if h%4 in (0,3) else E
        Z=np.empty_like(V)
        assert V.flags.c_contiguous and F.flags.c_contiguous
        rc=mv.walk_counts(len(X),len(F),len(R),ptr(F),ptr(K),ptr(b),ptr(V),ptr(Z),
                          h,h%4,1000000,10,ptr(J))
        print('turn',h,'rc',rc,J[:7].tolist(),'s',round(time.monotonic()-t,2),flush=True)
        if rc<0:break
        assert ((0<=Z)&(Z<=b)).all()
        V=Z
        np.save('tmp/move2.npy',V)
        if not rc:
            save(row,q,X,Z,E)
            print('ok',row,flush=True)
            return
if __name__=='__main__':go(*map(int,sys.argv[1:]))
