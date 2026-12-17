"""Exact opposite-edge tests, four-point tables at prescribed cardinality.
The projected 7-point maximum uses certificates/aux8.json.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from collections import Counter
import sys
import numpy as np
F=Q(1,2)
a=Q(999,2000)
L0,T=Q(-199,1000),Q(-11,64)
J0,J1=Q(347,1000),Q(499,1000)
S=Q(251,1000)
D=Q(753,1000)
def prove():
    assert F>=a>F*F and -1<L0<T<4*a*a-1
    L=2*a*a/(1+T);H=F/(1+L0)
    assert F<L<H<1 and 2*a*a/(1+L0)<Q(5,8)
    assert 0<J0<=(2*L-1)/(3-4*L) and (4*H-1)/3<=J1<F
    assert 8*a*a>1 and (1+F-4*a*a)/(1+2*F)<=S
    R=2*a*a/(1+F)
    assert (T-R)/(1-R)<=-D
    # Three neighbours at cosine <= -D are impossible.
    assert 9*D*D>3+6*S
    # Cycles of length 3,...,7. Sum test, then two weighted sums.
    for m in range(3,6):
        assert 1-2*D+(m-3)*S<0
    c=[1,2,2,1]
    for m in [6,7]:
        u=c+[0]*(m-len(c))
        h=8-m
        assert sum(u)**2>=h*m
        A=[sum(u[i]*u[(i+j)%m] for i in range(m))-h for j in range(m)]
        assert A[1]>0 and A[2]>=0 and A[0]-2*A[1]*D+2*A[2]*S<0
        assert A[1]==A[-1] and A[2]==A[-2] and not any(A[3:-2])
    for q in range(5):
        assert q-3<=Q(comb(q,2)-q,2)<=int(q==4)
    for q in range(8):
        assert max(q-1,0)<=Q(6,7)*q<=6
def census(path):
    with np.load(path,allow_pickle=False) as f:
        X=f['x4'];W=f['w'];N=f['N'].item()
    if not (type(N)==int and N==43 and X.shape==(len(W),6) and min(W)>0 and W.dtype==X.dtype==np.float64):raise ValueError(path)
    Z=max(float(b).as_integer_ratio()[1] for b in W)
    b=[int(x*Z) for x in W.tolist()]
    vals={x:Q(float(x)) for x in np.unique(X)}
    assert min(vals.values())>=-1 and max(vals.values())<=F
    E=list(combinations(range(4),2))
    C=Counter();U=Counter();B=Counter()
    for row,m in zip(X.tolist(),b):
        x=[vals[z] for z in row];e=dict(zip(E,x))
        for j,(i,k) in enumerate(E):
            t=x[j];r=x[5-j]
            q=sum(all(e[tuple(sorted((u,v)))]>=a for u in (i,k)) for v in range(4) if v!=i and v!=k)
            C[t]+=m;U[t]+=q*m
            if q==2:B[t,r]+=m
    mass=sum(C.values())
    assert mass==6*sum(b)
    w=Q(comb(N,2),mass)
    n=N-2
    c=w*sum(v for t,v in C.items() if L0<=t<=T)
    d=w*sum(v for r,v in C.items() if J0<=r<=J1)
    q=w*n/2*sum(v for t,v in U.items() if L0<=t<=T)
    z=w*n/2*sum(v for r,v in U.items() if J0<=r<=J1)
    scale=w*comb(n,2)
    p=scale*sum(v for (t,r),v in B.items() if L0<=t<=T)
    o=scale*sum(v for (t,r),v in B.items() if L0<=t<=T and J0<=r<=J1)
    def selected(t,r):
        L=2*a*a/(1+t)
        return (2*L-1)/(3-4*L)<=r<=(1-t)/(3*(1+t))
    oo=scale*sum(v for (t,r),v in B.items() if L0<=t<=T and selected(t,r))
    assert all(B[t,r]==B[r,t] for t,r in B)
    print('table',path,sha256(Path(path).read_bytes()).hexdigest())
    Y=(c,d,q,z,p,q-3*c,(p-q)/2,oo,o,6*z/7,6*d)
    for label,u in zip('CI CJ QI QJ PI A E restricted B H G'.split(),Y):
        print(label,u,float(u))
    if Path(path).stem in ['gl1420','fg1420']:
        assert q-3*c>6*z/7 and (p-q)/2>o
        if Path(path).stem=='gl1420':assert q-3*c>6*d
    return Y
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    prove()
    for file in sys.argv[1:]:census(file)
