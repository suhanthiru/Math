"""Construct candidate scale-two tables for the new eight-party lifts."""
import gridsolve
from gridsolve import *
from probe import load
from boxcheck import data
import json,sys
libh=ct.CDLL(str(Path('tmp/hballs.dll' if os.name=='nt' else 'tmp/hballs.so').resolve()))
def lists(n,L,R,X,steps,parity=True,trace=False):
    t=time.monotonic()
    Y=output_labels(R,230000)
    if parity and all(a%2==0 for a in steps):Y=Y[(Y.sum(1)%2)==0]
    N=len(X);m=len(Y);w=(m+63)//64
    top=max(steps)
    gb=((1 if trace else 2)*N+(top+1)*m)*w*8/1e9
    print('labels',len(Y),'bitsets',w,'GB',round(gb,2),flush=True)
    if w>(1850 if trace else 1024) or gb>(9.8 if trace else 11.4):raise MemoryError('large instance')
    P=np.ascontiguousarray(packed(R,Y)[:,:(sum(b for _,b in R)+63)//64])
    d=costs(n,R,Y)
    D=np.empty((N,w),np.uint64);C=np.empty(N,np.int32)
    dx=costs(n,L,X)
    stride=int(dx.max())+1
    A=np.zeros((n+1,stride,w),np.uint64)
    for j,p in enumerate(d.T):
        for k in range(stride):
            a=np.packbits(p<=k,bitorder='little')
            A[j,k].view('u1')[:len(a)]=a
    assert dx.flags.c_contiguous and dx.dtype==np.int32
    r=libh.build_pins(N,w,n+1,stride,ptr(dx),ptr(A),ptr(D),ptr(C))
    print('counts',r,C.min(),C.max(),C.sum(),'sec',round(time.monotonic()-t,2),flush=True)
    assert not r
    B=np.zeros((top+1,m,w),np.uint64)
    rc=libh.build_balls(m,P.shape[1],ptr(P),top,sum(1<<s for s in set(steps)),ptr(B))
    assert not rc
    print('balls sec',round(time.monotonic()-t,2),flush=True)
    return Y,C,D,B,P

def save(v,tag):
    n,L,R=terms(v,2)
    steps=[a for m,a in L];G=[0]*len(L)
    z=np.load(f'tmp/grid_{tag}.npz')['Z']
    width=sum(b for m,b in R)
    T=np.zeros((len(z),width),dtype=np.uint8)
    pos=0
    for i,(m,a) in enumerate(R):
        T[:,pos:pos+a]=z[:,i,None]>np.arange(a)
        pos+=a
    meta=dict(vector=v,k=2,steps=steps,groups=G,format='bits-le')
    path=f'tmp/yes_{tag}.bits.gz'
    Path(path).write_bytes(gzip.compress(json.dumps(meta).encode()+b'\n'+np.packbits(T,axis=1,bitorder='little').tobytes(),mtime=0))
    _,st=data(v,path,steps,G,2)
    print('CHECKED',tag,st,flush=True)

def run(name):
    v=load(name);n,L,R=terms(v,2)
    tag='lift_'+name.replace(':','_')
    steps=[a for m,a in L];G=[0]*len(L)
    gridsolve.lists=lists
    if Path(f'tmp/grid_{tag}.npz').exists() or test(v,steps,G,tag,scale=2,seed=313,cap=18,rounds=1,dur=45):
        save(v,tag)
if __name__=='__main__':
    for name in sys.argv[1:]:
        try:run(name)
        except MemoryError:print('skip',name,flush=True)
