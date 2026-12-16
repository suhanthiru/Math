"""Trace extraction and greedy minimization of a failed scale-two list problem."""
from hsearch import *
from separate import separate
from rank import flowcut
from shrink import clean
libtrace=ct.CDLL(str(Path('tmp/tracegrid.dll' if os.name=='nt' else 'tmp/tracegrid.so').resolve()))

def call(X,E,D,C,B,Y,cap=18):
    order=np.argsort(C,kind='stable').astype(np.int32)
    trace=np.empty((max(10000,10*len(C)),2),np.int32)
    stats=np.zeros(8,np.int32)
    r=libtrace.tracegrid(len(C),len(Y),len(E),ptr(E),ptr(C),ptr(D),ptr(B),ptr(order),cap,len(trace),ptr(trace),ptr(stats))
    if r<=0:
        if r<0:raise RuntimeError('trace error '+str(r))
        return
    core={r-1}
    for i,j in reversed(trace[:stats[0]].tolist()):
        if i in core:core.add(j)
    return sorted(core)

def rel(X,L):
    return np.concatenate(list(grid_edges(X,L,'real')))
def conduct(tag,cap=18,limit=240,k=2):
    t=time.monotonic();v=load(tag);name=tag.replace(':','_')
    n,L,R=terms(v,k);steps=[w for _,w in L];G=[0]*len(L)
    X,E=box(L,steps,G)
    Y,C,D,B,P=lists(n,L,R,X,steps,trace=True)
    M=call(X,E,D,C,B,Y,cap)
    print('first',tag,'size',M and len(M),'sec',round(time.monotonic()-t,2),flush=True)
    if M is None:return
    X=X[M].copy()
    del C,D,E
    dx=costs(n,L,X);d=costs(n,R,Y)
    stride=int(dx.max())+1;w=(len(Y)+63)//64
    A=np.zeros((n+1,stride,w),np.uint64)
    for j,p in enumerate(d.T):
        for i in range(stride):
            a=np.packbits(p<=i,bitorder='little')
            A[j,i].view('u1')[:len(a)]=a
    D=np.empty((len(X),w),np.uint64);C=np.empty(len(X),np.int32)
    r=libh.build_pins(len(X),w,n+1,stride,ptr(dx),ptr(A),ptr(D),ptr(C))
    assert not r
    E=rel(X,L)
    def remove(N):
        lookup=np.full(len(X),-1,int)
        lookup[N]=np.arange(len(N))
        e=E.copy();e[:,:2]=lookup[e[:,:2]]
        e=e[(e[:,:2]>=0).all(1)]
        h=call(X[N],e,D[N],C[N],B,Y,max(cap,45))
        return None if h is None else [N[i] for i in h]
    I=list(range(len(X)))
    rng=np.random.default_rng(441)
    for z in [0,10,6,3,1]:
        if time.monotonic()-t>limit:break
        if z==0:
            T=remove(I)
            if T:I=T
            continue
        A0=rng.permutation(I)
        for off in range(0,len(A0),z):
            if time.monotonic()-t>limit:break
            skip=set(A0[off:off+z])
            N=[j for j in I if j not in skip]
            if not N or len(N)==len(I):continue
            T=remove(N)
            if T:I=T
        print('trim',z,len(I),'time',round(time.monotonic()-t,2),flush=True)
    del D,B,P
    obj=dict(vector=v,k=k,core=X[I].tolist(),mode='real')
    Path(f'tmp/core_h_{name}_real_par.json').write_text(json.dumps(obj))
    W=[tuple(i//k for i in x) for x in obj['core']]
    if len(W)>450:return
    r=separate(v,W,limit=75,method='highs-ds')
    if isinstance(r,tuple):
        g=clean(r[0],8)
        S=flowcut(g,8)
        print('exclusion',name,'graph',g['vertices'],len(g['edges']),'gap',np.dot(v,S),flush=True)
        assert np.dot(v,S)<0
        Path(f'tmp/graph_h_{name}_negative.json').write_text(json.dumps(dict(vector=v,graph=g,entropy=S)))
if __name__=='__main__':
    for name in sys.argv[1:]:conduct(name)
