"""Integer star inequality by Möbius inversion. This expression uses no cap bound.
b=2*D-2*binom(D,2)+binom(D,3)=D(D-4)(D-5)/6 is nonnegative for integral D>=0.
"""
from math import comb
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import gzip,json,sys
import numpy as np

def stats(col):
    return [sum(v*comb(i,r) for i,v in col.items()) for r in range(4)]
def values(rows,kind,threshold,N):
    hist=Counter()
    for edges,mass in rows:
        s={1:2,3:3,6:4}[len(edges)]
        k=[0]*s
        for (i,j),e in zip(combinations(range(s),2),edges):
            if 256*e<=-threshold:
                k[i]+=1;k[j]+=1
        if kind=='fixed':
            for z in k:hist[z]+=mass
        else:hist[s-1]+=mass*k.count(s-1)
    if kind=='fixed':
        raw=stats(hist)
        return [F(raw[j]*comb(N-1,j),raw[0]*comb(3,j)) for j in range(4)]
    else:return [F(hist[j],N) for j in range(4)]

def input_file(p):
    if p.suffix=='.gz':
        W=json.loads(gzip.decompress(p.read_bytes()))
        return (([F(z,1<<W['Q']) for z in e],v) for k,e,v in W['atoms']),'free',W['Nnum']
    with np.load(p) as f:
        X=f['x4'];w=f['w'];N=int(f['N'])
    assert X.dtype==np.float64 and len(w)==len(X)
    b=[float(z).as_integer_ratio() for z in w]
    q=max(t for _,t in b)
    return ((e,u*(q//t)) for e,(u,t) in zip(X,b)),'fixed',N

def score(h,r):
    return 6*h[3]-4*r*h[2]+r*(r+1)*h[1]
def run(file,a=182,r=3):
    p=Path(file)
    # All comparisons on dyadics against an exactly representable threshold.
    rows,kind,N=input_file(p)
    h=values(rows,kind,a,N)
    print(p.name,'expected binomials',*[round(float(v),8) for v in h[1:]])
    v=score(h,r)/6
    print('threshold',a,'r',r,'score',v,float(v))
    for k in range(43):
        assert k*(k-r-1)*(k-r-2)==6*comb(k,3)-4*r*comb(k,2)+r*(r+1)*k>=0
    if p.name=='g1420c.npz':assert v==-F(13963338359377205581169,27101341501624949900182)
    if p.name=='g1422c.npz':assert v==-F(358431764921732636052569,1138256343068247921680528)
    return v
if __name__=='__main__':
    for p in sys.argv[1:]:run(p)
