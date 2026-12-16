"""Heuristic discovery only. The proof is independent of floating point and SciPy."""
from pathlib import Path
import sys, json
sys.path.insert(0,'.deps')
import numpy as np
from itertools import combinations as choose
from scipy.optimize import linprog
from math import comb
D=63*10**18
C=10**11
w=np.fromfile('correia/cert.bin',dtype='<i8',count=5120).reshape(1024,5)
values, idx=np.unique(w,return_inverse=True)
idx=idx.reshape(w.shape)
def prepare():
    if not Path('scores.npy').exists():
        def gen():
            for l in open('correia/hosts.txt'):
                h,a,b,c,u,v,_=map(int,l.split())
                yield h,a/D,b/D,c/D,(h.bit_count()*(D//35)+a+b+c+6000000*u)/D,1+v/(105*C)
        t=np.array(list(gen()))
        assert len(t)==1295600
        np.save('scores',t)
    t=np.load('scores.npy')
    return t[:,0].astype(np.int64), t[:,1:4],t[:,4],t[:,5]

def bit(i,j,k):
    i,j,k=sorted((i,j,k))
    return i+comb(j,2)+comb(k,3)

def features(h):
    out=np.empty((len(h),21),dtype=np.uint16)
    for j,(a,b) in enumerate(choose(range(7),2)):
        r=[i for i in range(7) if i not in (a,b)]
        bits=[bit(*t) for t in sorted(choose(r,3),key=lambda t:t[::-1])]+[bit(i,a,b) for i in r]
        out[:,j]=sum(((h>>v)&1)<<i for i,v in enumerate(bits))
    return out

def degree(p):
    v=np.arange(32768)[:,None]
    out=np.zeros((32768,len(values)))
    for i in range(5):
        out[v[:,0],idx[v[:,0]%1024,i]]+=(((v[:,0]>>(10+i))&1)-p)/105
    return out
def solve():
    h,L,n,s=prepare()
    f=n/s
    print('ratio',max(f),h[f.argmax()], 'gaps',[(g,int((f>max(f)-g).sum())) for g in [1e-7,1e-6,1e-5,1e-4,.001,.01]])
    print('sizes',s.min(),s.max(),L.min(axis=0),L.max(axis=0),len(values))
    ref=.557300
    if not Path('features.npy').exists():
        np.save('features',np.concatenate([features(x) for x in np.array_split(h,20)]))
    F=np.load('features.npy')
    top=np.argpartition(-f,999)[:1000]
    base=(n-ref*s)*1e6
    scale=5000
    for step in range(14):
        A=degree(ref)
        scores=A[F[top]].sum(axis=1)
        B=np.column_stack([scores,L[top],-s[top]])
        res=linprog([0.]*(B.shape[1]-1)+[1.],A_ub=B,b_ub=-base[top],bounds=[(-scale,scale)]*(B.shape[1]-1)+[(None,None)],method='highs-ds')
        assert res.success,res.message
        d=res.x[:-4]; g=res.x[-4:-1]
        resid=(base+(A@d)[F].sum(axis=1)+L@g)/s
        print(step,len(top),res.fun,max(resid),np.max(abs(d)),g,flush=True)
        target=np.flatnonzero(resid>res.fun+1e-7)
        if len(target)>600: target=np.argpartition(-resid,599)[:600]
        if not len(target):break
        top=np.unique(np.r_[top,target])
    Path('dual.txt').write_text('\n'.join(f'{i} {y}' for i,y in zip(h[top],-res.ineqlin.marginals) if y>0))
    delta=np.rint(d*1e5).astype('i8')
    weights=w+delta[idx]
    shifts=[int(round(i*1e6)) for i in g]
    Path('preliminary.json').write_text(json.dumps(dict(shift=shifts,delta={str(int(v)):int(x) for v,x in zip(values,delta)}),indent=2))
    print('candidate',shifts,weights.sum(axis=1).min(),weights.sum(axis=1).max())
if __name__=='__main__':solve()
