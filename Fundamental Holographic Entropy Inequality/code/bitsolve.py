"""Find a full merged proof with bounded memory. A failure has no negative meaning."""
from parity import *
from stars import hipvec
import gzip
dll=ct.CDLL(str(Path('tmp/bitsolve2.dll' if os.name=='nt' else 'tmp/bitsolve2.so').resolve()))

def prepare(n,L,R):
    start=time.monotonic()
    N=1<<len(L)
    Y=output_labels(R)
    w=(len(Y)+63)//64
    print('prepare',N,'x',len(Y),w,'words',flush=True)
    assert w<=1024 and w*N<180000000
    M=sets(n,R,Y)
    yp=Y.sum(1)%2
    par=[int.from_bytes(np.packbits(yp==h,bitorder='little').tobytes(),'little') for h in range(2)]
    assert all((sum(x)-sum(y))%2==0 for x,y in zip(pins(n,L),pins(n,R)))
    D=np.empty((N,w),np.uint64)
    C=np.empty(N,np.int32)
    width=np.array([b for m,b in L],np.int32)
    for i in range(0,N,65536):
        base=np.arange(i,min(N,i+65536),dtype=np.int32)
        X=(((base[:,None]>>np.arange(len(L),dtype=np.int32))&1)*width)
        xp=X.sum(1)%2
        words=[]
        for j,(p,b) in enumerate(zip(candidates(n,L,X,M),xp)):
            v=p&par[b]
            C[i+j]=v.bit_count()
            words.append(v.to_bytes(w*8,'little'))
        D[i:i+len(X)]=np.frombuffer(b''.join(words),dtype=np.uint64).reshape(len(X),w)
    assert C.min()>=1
    print('domains',C.min(),C.mean(),C.max(),round(time.monotonic()-start,3),flush=True)
    B=np.zeros((int(width.max()+1),len(Y),w),np.uint64)
    assert B.nbytes<1000000000
    P=packed(R,Y)
    for i in range(0,len(Y),128):
        gaps=np.bitwise_count(P[i:i+128,None,:]^P[None,:,:]).sum(2)
        for d in set(width):
            vals=np.packbits(gaps<=d,axis=1,bitorder='little')
            B[d,i:i+len(vals)].view('u1')[:,:vals.shape[1]]=vals
    return Y,C,D,B,width

def search(tag='F7',cap=5,mode=1,seed=0,seconds=180):
    v=hipvec(tag)
    n,L,R=terms(v)
    cache=Path('tmp')/f'bprep_{tag}.npz'
    if not cache.exists():
        Y,C,D,B,width=prepare(n,L,R)
        np.savez(cache,Y=Y,C=C,D=D,B=B,width=width)
    else:
        with np.load(cache) as r:
            Y,C,D,B,width=[r[k] for k in ('Y','C','D','B','width')]
    N=len(C)
    order=np.argsort(C+np.random.default_rng(seed).random(N)).astype(np.int32)
    out=np.empty(N,np.int32)
    info=np.zeros(10,np.int32)
    t=time.monotonic()
    res=dll.bitsolve(N,len(Y),len(L),ptr(width),ptr(D),ptr(B),ptr(C),ptr(order),ptr(out),seed,cap,mode,seconds,ptr(info))
    print('result',res,'initial/fixed/steps/pops/current/scan/high/depth/conflicts',info[:9].tolist(),round(time.monotonic()-t,3),flush=True)
    if res!=-1:
        np.savez(f'tmp/bfail_{tag}.npz',out=out,info=info,res=res,order=order)
        return False
    assert (out>=0).all()
    P=packed(R,Y)[out]
    for i,b in enumerate(width):
        data=P.reshape((-1,2,1<<i,4))
        gap=np.bitwise_count(data[:,0]^data[:,1]).sum(2)
        assert gap.max()<=b
    assert sum(b for m,b in R)<=64
    meta=dict(n=n,vector=v,k=1,mode='full',reduced=False,format='uint64-le')
    with open(f'certificates/{tag}_full.u64.gz','wb') as raw:
        with gzip.GzipFile(fileobj=raw,mode='wb',compresslevel=6,mtime=0,filename='') as f:
            f.write(json.dumps(meta).encode()+b'\n')
            f.write(P[:,0].astype('<u8').tobytes())
    print('candidate saved',flush=True)
    return True

if __name__=='__main__':search(sys.argv[1],*map(int,sys.argv[2:]))
