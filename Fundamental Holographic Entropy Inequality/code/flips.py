from pathlib import Path
import numpy as np
import time,ctypes as ct,sys,gzip,json
from verify import unpack
from boxcheck import data
fl=ct.CDLL(str(Path('tmp/flips.dll').resolve()))
def ptr(x):
    assert x.flags.c_contiguous
    return ct.c_void_p(x.ctypes.data)
def check(v,E,dx):
    assert v.dtype==np.uint64 and v.shape==(len(dx),2)
    p=v[np.argmin(dx,axis=0)]
    for j,y in enumerate(p):
        assert (np.bitwise_count(v^y).sum(1)<=dx[:,j]).all()
    num=0
    for chunk in np.array_split(E,80):
        i,j,w=chunk.T
        num+=int((np.bitwise_count(v[i]^v[j]).sum(1)>w).sum())
    return num
def save(v,tag='T8',name='flipped',groups=None):
    q=json.loads(Path(f'records/{tag}.json').read_text())
    n,L,R=unpack(q,2)
    steps=[w for S,w in L]
    groups=groups or [0]*len(L)
    meta=dict(vector=q,k=2,steps=steps,groups=groups,format='bits-le')
    path=Path(f'tmp/{name}_{tag}.bits.gz')
    width=(sum(w for X,w in R)+7)//8
    path.write_bytes(gzip.compress(json.dumps(meta).encode()+b'\n'+v.view('u1')[:,:width].tobytes(),mtime=0))
    print(path,data(q,path,steps,groups,2)[1],flush=True)
def work(name,seed=333,bound=80000,seconds=45,tag='V7p_corner_12',paper='T8',cache=None):
    t=time.monotonic()
    q=json.loads(Path(f'records/{paper}.json').read_text())
    f=np.load(cache or f'tmp/short_{tag}_48_11.npz')
    v=np.load(f'tmp/{name}.npy')
    if v.ndim==1:
        assert v.min()>=0
        v=f['P'][v]
    dx=f['dx'];E=f['E']
    p=v[np.argmin(dx,axis=0)]
    stats=np.zeros(6,np.int32)
    r=fl.components(len(dx),len(E),ptr(E),len(p),ptr(p),ptr(dx),ptr(v),2*sum(-b for b in q if b<0),seed,bound,10,seconds,ptr(stats))
    print('flips',r,stats.tolist(),round(time.monotonic()-t,2),flush=True)
    assert r>=0 and check(v,E,dx)==r
    np.save(f'tmp/flip_{name}.npy',v)
    if not r:save(v,paper)
    return v,r
if __name__=='__main__':work(sys.argv[1],*map(int,sys.argv[2:]))
