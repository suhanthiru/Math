from nearseed import *
dll=ct.CDLL(str(Path('tmp/repairfifo.dll' if os.name=='nt' else 'tmp/repairfifo.so').resolve()))
def run(row,limit=240):
    q,X,Y,_=load_row(row)
    n,L,R=terms(q)
    with np.load(f'tmp/seedlist_{row}.npz') as f:P,S,C,E=f['P'],f['S'],f['C'],f['E']
    V=np.load(f'tmp/focused{row}.npy')
    t=time.monotonic()
    A,B,H=E.T
    bad=np.bitwise_count(P[V[A]]^P[V[B]]).sum(1)>H
    flag=np.full(len(C),15,np.int32)
    flag[A[bad]]=0;flag[B[bad]]=0
    for k in range(1,13):
        h=np.minimum(flag[A],flag[B])<k
        flag[A[h]]=np.minimum(flag[A[h]],k)
        flag[B[h]]=np.minimum(flag[B[h]],k)
    print('bad',int(bad.sum()),'distance',np.bincount(flag).tolist(),flush=True)
    stats=np.zeros(10,np.int32)
    for it,seed in enumerate([4,147,18,21,14,15,317]):
        if Path(f'certificates/six/{row}.bits.gz').exists():return
        mode=[27,25,19,17,27,27,16][it]
        N=len(C)
        rnd=np.random.default_rng(seed).random(N)
        z=[C,C,C+flag,C+flag,flag*1000+C,C-flag,C][it]
        order=np.argsort(z+rnd).astype(np.int32)
        D=np.arange(len(P),dtype=np.int32)
        Z=np.empty(N,np.int32)
        x=time.monotonic()
        rc=dll.search(N,len(P),len(E),ptr(E),ptr(P),ptr(S),ptr(C),ptr(D),ptr(order),
                      ptr(V),None,None,None,ptr(Z),mode,seed,25000,len(D)+10,limit,ptr(stats))
        print(row,mode,rc,'hits',int((Z>=0).sum()),N,stats.tolist(),round(time.monotonic()-x,2),flush=True)
        if rc==0:
            assert min(Z)>=0
            W=decode(P[Z],R)
            if not Path(f'certificates/six/{row}.bits.gz').exists():save(row,q,X,W,E)
            print('ok',row,round(time.monotonic()-t,2),flush=True)
            return True
if __name__=='__main__':run(*map(int,sys.argv[1:]))
