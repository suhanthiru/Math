from nearseed import *
from greedy import dll
def attempt(row,prune=True):
    q,X,Y,E=load_row(row)
    n,L,R=terms(q)
    t=time.monotonic()
    P,S,C,D=lists(R,X,Y,25000000)
    if prune:
        b=ct.CDLL(str(Path('tmp/boxarc.dll' if os.name=='nt' else 'tmp/boxarc.so').resolve()))
        S=np.append(S,np.int32(len(P)))
        u=b.seedbox(len(X),len(E),ptr(E),ptr(P),ptr(S),ptr(C),ptr(D))
        if u>=0:print('empty interval',u,flush=True);return False
        print(row,'filtered',len(P),int(C.sum()),int(C.max()),round(time.monotonic()-t,2),flush=True)
        E=E[np.argsort(np.minimum(C[E[:,0]],C[E[:,1]]),kind='stable')]
        S=S[:-1]
    rc,num=shrink(P,E,S,C,D)
    if rc>=0:print('empty',row,flush=True);return False
    print(row,'propagated',int(C.sum()),int(C.max()),round(time.monotonic()-t,2),flush=True)
    N=len(X)
    stats=np.zeros(10,np.int32)
    Z=np.empty(N,np.int32)
    for mode,seed in [(1,0),(9,4),(1,7),(0,5)]+[(1+8*(k%2),123+k) for k in range(50)]:
        order=np.argsort(C+np.random.default_rng(seed).random(N)).astype(np.int32)
        rc=dll.search(N,len(P),len(E),ptr(E),ptr(P),ptr(S),ptr(C),ptr(D),ptr(order),
                      None,None,None,None,ptr(Z),mode,seed,500,min(len(D)+10,18000000),8,ptr(stats))
        print(row,mode,rc,'hits',int((Z>=0).sum()),N,stats[:6].tolist(),round(time.monotonic()-t,2),flush=True)
        if rc==0:
            assert min(Z)>=0
            W=decode(P[Z],R)
            save(row,q,X,W,E)
            print('ok',row,round(time.monotonic()-t,2),flush=True)
            return True
    return None

if __name__=='__main__':
    for r in get():
        row=r['row']
        if len(sys.argv)>1 and str(row) not in sys.argv[1:]:continue
        if not Path(f'certificates/six/{row}.bits.gz').exists():attempt(row)
