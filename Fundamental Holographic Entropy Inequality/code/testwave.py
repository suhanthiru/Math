"""Debug implication waves. Only a guide to the full search."""
import numpy as np
from pathlib import Path
from types import SimpleNamespace
import ctypes as ct,time,sys
lib=ct.CDLL(str(Path('tmp/testwave.dll').resolve()))
def ptr(x):assert x.flags.c_contiguous;return ct.c_void_p(x.ctypes.data)
def work(k=48,cap=22,seed=313,mode=0,tries=120,scan=0,prior=0,tag='V7p_corner_12',cache=None):
    t=time.monotonic()
    path=cache or ('tmp/short_'+tag+'_48_11.npz')
    with np.load(path) as f:
        a=SimpleNamespace(**{key:f[key] for key in f.files if key!='X'})
    a.N=len(a.C);a.m=len(a.P);a.nall=len(a.rev);a.stride=a.A.shape[1]
    a.K=a.D.shape[1];assert k<=a.K
    K=a.K;N=a.N
    C=a.C;D=a.D
    E=a.E[(C[a.E[:,0]]<=k)&(C[a.E[:,1]]<=k)]
    del a.E
    C[C>k]=K+1
    order=np.argsort(C+np.random.default_rng(seed).random(N)).astype(np.int32)
    Z=np.empty(N,np.int32);stats=np.zeros(10,np.int32)
    trace=np.empty((N*8,2),np.int32)
    if prior==1:hint=np.load(f'tmp/big_{tag}_short{K}_0.npy')
    elif prior:hint=np.load(f'tmp/smallsol_{tag}_{prior}.npy')
    else:hint=None
    print('loaded',len(C),len(E),round(time.monotonic()-t,2),flush=True)
    r=lib.waves(N,a.m,K,a.stride,ptr(a.A),ptr(a.dx),ptr(a.dy),len(E),ptr(E),ptr(C),ptr(D),ptr(a.P),ptr(a.idx),ptr(a.rev),a.nall,ptr(a.yoff),ptr(a.ystep),ptr(order),cap,mode,seed,ptr(Z),ptr(trace),len(trace),ptr(stats),tries,ptr(hint) if hint is not None else None,scan)
    print('result',r,stats[:4],(C==1).sum(),np.bincount(C)[:10],round(time.monotonic()-t,2),flush=True)
    out=f'tmp/wave_{tag}_{k}_{cap}_{seed}_{mode}_{tries}_{scan}_{prior}'
    if not r:
        np.save(out+'.npy',Z)
        i,j,w=E.T
        idx=(Z[i]>=0)&(Z[j]>=0)
        for chunk in np.array_split(E[idx],35):
            i,j,w=chunk.T
            assert (np.bitwise_count(a.P[Z[i]]^a.P[Z[j]]).sum(1)<=w).all()
    if r>0:
        used={r-1};small=[]
        for x,y in trace[:stats[2]][::-1]:
            if int(x) in used:
                used.add(int(y))
                if x==y:small.append(int(x))
        print('trace',len(used),'pivots',small[:32],flush=True)
        np.save(out+'_trace.npy',np.array(sorted(used)))
    return r
if __name__=='__main__':work(*map(int,sys.argv[1:]))
