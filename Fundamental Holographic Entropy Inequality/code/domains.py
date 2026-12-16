from bitsolve import *
from slice import support_solver
dll=ct.CDLL(str(Path('tmp/bitsolve3.dll' if os.name=='nt' else 'tmp/bitsolve3.so').resolve()))
def pairs64(X,Z,L,R):
    u=packed(L,X)[:,0].copy();v=packed(R,Z)[:,0].copy()
    assert sum(b for _,b in L)<=64 and sum(b for _,b in R)<=64
    a,b=ct.c_int(0),ct.c_int(0)
    dll.pairs64.restype=ct.c_longlong
    bad=dll.pairs64(len(X),ptr(u),ptr(v),ct.byref(a),ct.byref(b))
    print('pairs',len(X)*(len(X)-1)//2,'bad',bad,'first',a.value,b.value,flush=True)
    if bad:print(X[a.value],X[b.value],Z[a.value],Z[b.value],flush=True)
    return bad

def run(tag='F7',cap=48):
    t=time.monotonic()
    n,L,R=terms(hipvec(tag))
    if tag=='F7':
        with np.load('tmp/hull_solution.npz') as a:
            pairs64(a['X'],a['Z'],L,R)
    with np.load(f'tmp/bprep_{tag}.npz') as r:
        Y,C,D,B,width=[r[k] for k in ('Y','C','D','B','width')]
    N=len(C);out=np.empty(N,np.int32);info=np.zeros(10,np.int32)
    order=np.argsort(C,kind='stable').astype(np.int32)
    print('start',C.sum(),round(time.monotonic()-t,2),flush=True)
    res=dll.bitsolve(N,len(Y),len(L),ptr(width),ptr(D),ptr(B),ptr(C),ptr(order),ptr(out),1,cap,-1,360,ptr(info))
    print('AC',res,C.sum(),np.bincount(C)[:24],round(time.monotonic()-t,3),flush=True)
    assert res==-1
    np.savez(f'tmp/bac_{tag}.npz',Y=Y,C=C,D=D,B=B,width=width)
    print('done',round(time.monotonic()-t,2),flush=True)

def listed(tag='F7',maxc=30):
    t=time.monotonic()
    n,L,R=terms(hipvec(tag))
    with np.load(f'tmp/bac_{tag}.npz') as r:Y,C,D,width=[r[k] for k in ('Y','C','D','width')]
    m=np.flatnonzero(C<=maxc).astype(np.int32)
    X=(((m[:,None]>>np.arange(len(L),dtype=np.int32))&1)*width).astype(np.uint8)
    labels=[]
    for i in range(0,len(m),8192):
        seq=np.unpackbits(D[m[i:i+8192]].view(np.uint8),axis=1,bitorder='little')
        labels.append(np.nonzero(seq)[1].astype(np.int32))
    del D
    D=np.concatenate(labels)
    C=C[m];S=(np.cumsum(C)-C).astype(np.int32)
    E=np.concatenate(list(grid_edges(X,L,'full')))
    print('CSP',len(m),len(D),len(E),'sec',time.monotonic()-t,flush=True)
    np.savez(f'tmp/par_{tag}bac_full.npz',X=X,E=E,C=C,D=D,S=S,Y=Y,m=m,cap=maxc)

def sat(tag,t,conf=20000):
    n,L,R=terms(hipvec(tag))
    with np.load(f'tmp/par_{tag}bac_full.npz') as r:
        C,Y,E,D,S=[r[k] for k in ('C','Y','E','D','S')]
    support_solver(Y,S,C,D,E,L,R,C<=t,cf=conf,out=f'tmp/{tag}bac{t}.npy')

if __name__=='__main__':
    if sys.argv[1]=='prepare':
        run(sys.argv[2],int(sys.argv[3]))
        listed(sys.argv[2],int(sys.argv[4]))
    else:
        for t in map(int,sys.argv[2:]):sat(sys.argv[1],t)
