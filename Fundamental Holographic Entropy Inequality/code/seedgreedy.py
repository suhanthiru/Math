"""Try extensions of several small kernels. Negative results here have no force."""
from domains import *
def seed(mode):
    if mode=='h':
        with np.load('tmp/hull_repaired.npz') as a:
            return a['ids'],a['out']
    if mode=='r':
        from verify import read
        c=read('certificates/F7_real.json.gz')
        with np.load('tmp/bac_F7.npz') as a:Y=a['Y']
        X=np.array([x for x,y in c['table']])
        from fold import fold
        n,L,R=terms(c['vector'])
        # apply weighted RHS retraction if necessary
        Z=np.array([z for x,z in c['table']])
        for i,(m,b) in enumerate(R):
            for j,(p,w) in enumerate(R):
                if i<j and not m&p:
                    d=np.minimum(Z[:,i],Z[:,j])
                    Z[:,i]-=d;Z[:,j]-=d
        for _ in range(len(R)):
            for i,(m,b) in enumerate(R):
                for j,(p,w) in enumerate(R):
                    if i!=j and m&p==m:
                        d=np.minimum(Z[:,i],w-Z[:,j])
                        Z[:,i]-=d;Z[:,j]+=d
        ids=np.int32((X>0)@(1<<np.arange(20)))
        lab={tuple(y):i for i,y in enumerate(Y.tolist())}
        return ids,np.array([lab[tuple(z)] for z in Z.tolist()],np.int32)
    with np.load('tmp/par_F7bac_full.npz') as a:m=a['m']
    out=np.load(f'tmp/F7bac{mode}.npy')
    return m[out>=0],out[out>=0]

def search(mode,cap=12,seconds=45,heur=0,seedid=0):
    ids,out=seed(mode)
    print(mode,'seed',len(ids),flush=True)
    with np.load('tmp/bac_F7.npz') as r:
        Y,C,D,B,width=[r[k] for k in ('Y','C','D','B','width')]
    N=len(C)
    assert (((D[ids,out//64]>>(out%64).astype('uint64'))&1)==1).all()
    D[ids]=0
    D[ids,out//64]=np.uint64(1)<<(out%64).astype('uint64')
    C[ids]=1
    order=np.argsort(C+np.random.default_rng(seedid).random(N)).astype(np.int32)
    answer=np.empty(N,np.int32)
    info=np.zeros(10,np.int32)
    t=time.monotonic()
    res=dll.bitsolve(N,len(Y),len(width),ptr(width),ptr(D),ptr(B),ptr(C),ptr(order),ptr(answer),seedid,cap,heur,seconds,ptr(info))
    print(mode,'result',res,'initial/fixed/steps/pops/current/scan/high/depth/conflicts',info[:9].tolist(),round(time.monotonic()-t,3),flush=True)
    if res!=-1:return False
    assert (answer>=0).all()
    v=hipvec('F7')
    n,L,R=terms(v)
    P=packed(R,Y)[answer]
    meta=dict(n=n,vector=v,k=1,mode='full',reduced=False,format='uint64-le')
    with gzip.open(f'certificates/F7_full.u64.gz','wb') as f:
        f.write(json.dumps(meta).encode()+b'\n')
        f.write(P[:,0].astype('<u8').tobytes())
    print('candidate saved',flush=True)
    return True
if __name__=='__main__':
    for mode in sys.argv[1:]:
        if search(mode):break
