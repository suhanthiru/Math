"""Close induced domains under ambient constraints. For non-neighbours, we
only need a pair if no immediate input step toward the other stays in the list
at either end. Induct on the number of differing bits. Encoder uses additional
necessary AC and parity conditions, so success remains local.
"""
from domains import *
alib=ct.CDLL(str(Path('tmp/ambient.dll' if os.name=='nt' else 'tmp/ambient.so').resolve()))

def generate(tag='F7',t=5,save=False):
    n,L,R=terms(hipvec(tag))
    with np.load(f'tmp/par_{tag}bac_full.npz') as r:
        X,Y,E,C,S,D,m=[r[k] for k in ('X','Y','E','C','S','D','m')]
    assert all(sum(b for _,b in Q)<=64 for Q in (L,R))
    keep=C<=t
    E=E[keep[E[:,0]]&keep[E[:,1]]]
    idx=np.cumsum(keep,dtype='int32')-1
    E[:,:2]=idx[E[:,:2]]
    X=X[keep];C=C[keep];S=S[keep];m=m[keep]
    return extend(X,L,R,Y,E,C,S,D,m,t,save)

def extend(X,L,R,Y,E,C,S,D,m,t,save=False):
    start=time.monotonic()
    P=packed(R,Y); u=packed(L,X)[:,0].copy();v=P[:,0].copy()
    stats=np.zeros(4,np.int64)
    cap=5000000
    buf=np.empty((cap,3),np.int32)
    q=alib.enumerate(len(L),len(m),ptr(m),ptr(u),ptr(v),ptr(S),ptr(C),ptr(D),ptr(buf),cap,ptr(stats),100)
    print(t,'N',len(m),'edges',len(E),'extra',q,'stats',stats[:3].tolist(),'sec',round(time.monotonic()-start,2),flush=True)
    assert 0<=q<=cap
    E=np.concatenate([E,buf[:q]])
    del buf
    trace=np.zeros((1,2),np.int32)
    stamp=np.zeros(len(m),np.int32)
    clen=ct.c_int(0)
    empty=lib.propagate(len(m),len(E),ptr(E),ptr(P),ptr(S),ptr(C),ptr(D),int(C.max()),ptr(trace),ct.byref(clen),len(trace),ptr(stamp))
    print('AC',empty,'changes',clen.value,'sec',time.monotonic()-start,flush=True)
    if empty>=0:return
    if save:np.savez(f'tmp/par_F7amb{t}_full.npz',X=X,E=E,C=C,D=D,S=S,Y=Y,m=m,cap=t)
    return X,Y,E,C,S,D,m
def solve(t,cf=20000):
    rec=generate('F7',t,True)
    if not rec:return
    n,L,R=terms(hipvec('F7'))
    X,Y,E,C,S,D,m=rec
    return support_solver(Y,S,C,D,E,L,R,C<=t,cf=cf,out=f'tmp/F7amb{t}.npy')
if __name__=='__main__':
    for t in map(int,sys.argv[1:]):
        solve(t)
