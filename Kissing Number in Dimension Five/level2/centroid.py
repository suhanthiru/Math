"""Independent integer check of a cut by the global squared centroid norm.
Uses inclusion-exclusion on uncorrected whole-set energies, not edge formulas.
"""
from itertools import combinations
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from math import comb
from standalone import require,sha,bernstein,localizer_test
from collections import defaultdict
import sys,math

HERE=Path(__file__).resolve().parent
def integers(b):
    require(b.dtype==np.float64,'dtype')
    p=[float(x).as_integer_ratio() for x in b]
    d=max(r for q,r in p)
    return d,[q*(d//r) for q,r in p]

def certify(path):
    a=np.load(path,allow_pickle=False)
    n=int(a['N'])
    W,w=integers(a['w'])
    D,x=integers(a['x4'].ravel())
    require(n>=4 and len(x)==6*len(w) and min(w)>=0,'input')
    print('sha256',sha(Path(path).read_bytes()))
    E=list(combinations(range(4),2))
    idx=[]
    # In the Möbius transform, a given k-face occurs in C(4-k,s-k)
    # different s-faces. Include the positive (n-2)(n-3) scale.
    for k in [2,3,4]:
        f=sum(Q((-1)**(s-k)*comb(4-k,s-k),comb(n-s,4-s)) for s in range(k,5))
        c=f*(n-2)*(n-3)
        require(c.denominator==1,'integral coefficient')
        for I in combinations(range(4),k):
            idx.append((k,int(c),[E.index(J) for J in combinations(I,2)]))
    z=defaultdict(int)
    for i,v in enumerate(w):
        t=x[6*i:6*i+6]
        for k,c,I in idx:
            energy=k*D+2*sum(t[j] for j in I)
            a=c*v*energy
            for j in I:z[t[j]]+=a
    # binom(n,4)/binom(n,2)=(n-2)(n-3)/12.
    denom=12*D*sum(w)
    print('unit weight',Q(sum(z.values()),denom))
    signs=localizer_test(bernstein((z,D,denom),6))
    print('PASS all scalar weights through degree 6, smallest pivot',float(min(signs)))
    def test(a,b,c):
        h=lambda r:(D-2*r)*(a*D*D*r+b*D*r*r+c*r**3)**2
        value=Q(sum(h(r)*v for r,v in z.items()),denom*D**7)
        print('coefficients',a,b,c,'score',float(value))
        return value
    u=test(2,8,7)
    v=test(1,5,5)
    require(Q('-.008510')<u<Q('-.008509') and Q('-.003362')<v<Q('-.003361'),'wrong scores')
    print('PASS total-degree-eight separation, first score',u)
if __name__=='__main__':certify(sys.argv[1] if len(sys.argv)>1 else HERE/'certificates'/'fix1420.npz')
