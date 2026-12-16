"""Integer replay of edge-conditioned occupancy cuts on a fixed-N witness.
Each cut is (test, k, L, H, lo, hi), all thresholds in multiples of 1/256.
The root edge needs L <= 256t < H. Selected sites have lo <= 256r < hi
where r is xz (star), min(xz,yz) (both), or max(xz,yz) (either).
"""
from math import comb
from fractions import Fraction
from itertools import combinations
import json, sys, hashlib
from pathlib import Path
import numpy as np

def integer(u):
    a,b=float(u).as_integer_ratio()
    return 256*a//b
def verify(path,tests):
    f=np.load(path,allow_pickle=False)
    N=int(f['N']);w=f['w'];X=f['x4']
    if X.dtype!=np.float64 or w.dtype!=np.float64 or X.shape!=(len(w),6) or N<4 or N>1000:
        raise ValueError('data type or shape')
    cuts=json.loads(Path(tests).read_bytes().decode('utf-8-sig'))
    W=max(float(q).as_integer_ratio()[1] for q in w)
    v=[p*(W//q) for p,q in map(lambda x:float(x).as_integer_ratio(),w)]
    if min(v)<0 or sum(v)==0:raise ValueError('weight')
    print('SHA-256',hashlib.sha256(Path(path).read_bytes()).hexdigest(),hashlib.sha256(Path(tests).read_bytes()).hexdigest())
    a=np.array([[integer(u) for u in row] for row in X],dtype=np.int32).T
    G={}
    for (i,j),col in zip(combinations(range(4),2),a):G[i,j]=G[j,i]=col
    m=N-2
    low=None
    for cut in cuts:
        key,k,L,H,lo,hi=cut
        if not all(type(x) is int and abs(x)<10**4 for x in cut[1:]) or not(0<=k<m):raise ValueError(cut)
        value=np.zeros(len(w),np.int64)
        for i in range(4):
            for j in range(4):
                if i==j:continue
                s=(L<=G[i,j])&(G[i,j]<H)
                count=np.zeros(len(w),np.int64)
                for z in range(4):
                    if z in (i,j):continue
                    x=G[i,z];y=G[j,z]
                    if key=='star':q=x
                    elif key=='both':q=np.where(x<y,x,y)
                    elif key=='either':q=np.where(x>y,x,y)
                    else:raise ValueError(key)
                    count+=(lo<=q)&(q<hi)
                # 0, 1, 2 successes among an unordered pair.
                term=comb(m,2)*count*(count-1)-k*m*count+k*(k+1)
                value+=s*term
        V=sum(u*int(b) for u,b in zip(v,value))
        if V<0:raise ValueError(('cut',cut,Fraction(V,12*sum(v))))
        low=V if low is None else min(V,low)
    print('PASS',len(cuts),'integer cuts, N',N,'minimum mean',Fraction(low,12*sum(v)))
if __name__=='__main__':verify(*sys.argv[1:3])
