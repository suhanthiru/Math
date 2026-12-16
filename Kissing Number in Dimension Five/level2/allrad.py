"""All radial functions on a finite support at a prescribed angular degree.

The discrete indicator basis is a complete basis for the restriction of
every univariate function. Direct integer sums use no bounded-degree
approximation of the indicator. The output concerns prescribed size 43.
"""
from gridcheck import BASE, records, groups, unpack, read_zone, check, check_pd
from collections import defaultdict
from itertools import combinations,product
from math import comb,prod
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import sys,hashlib,numpy as np,time

def verify(path,d):
    t=time.monotonic()
    D,X,v=records(path)
    h=hashlib.sha256(Path(path).read_bytes()).hexdigest()
    ts=sorted(set(x for r in X for x in r));r=len(ts)
    print('sha256',h,'radius labels',r,ts,'/',D,'rows',len(X),flush=True)
    if r>35:raise ValueError('designed for small alphabets')
    H=groups(D,X,v)
    # For each ordered pair of labels cache the four-variable monomial
    # sums used by the normalized zonal terms. The other four lengths
    # depend only on these labels.
    raw=defaultdict(list)
    for K,c in H.items():
        z=unpack(K,c,D)
        raw[z[1],z[2]].append((*z[3:7],c))
    @lru_cache(None)
    def m(u,w,p,q,j,k):
        return sum(a*x**p*y**q*z**j*e**k for x,y,z,e,a in raw[u,w])
    hasher=hashlib.sha256()
    n=0
    for L,I,P in read_zone(d):
        y=len(I)
        q=y*r
        M=[[0]*q for j in range(q)]
        for h,u in enumerate(ts):
            for s,w in enumerate(ts):
                if not raw.get((u,w)):continue
                lengths=[2*(D+u),2*(D-u),2*(D+w),2*(D-w)]
                for (a,b),U in P.items():
                    c=sum(k*m(u,w,*e[:4])*prod(z**j for z,j in zip(lengths,e[4:])) for k,e in U)
                    i=h*y+I.index(a);j=s*y+I.index(b)
                    M[i][j]+=c;M[j][i]+=c
        # At an antipodal pair the first frame vector vanishes. Retain
        # only indices with no such factor.
        ix=[k*y+j for k,u in enumerate(ts) for j,a in enumerate(I) if u!=-D or L[0]==a]
        if len(ix)<q:
            check(all(not any(M[i]) for i in range(q) if i not in ix),'antipodal collapse')
            M=[[M[i][j] for j in ix] for i in ix]
        check(check_pd(M),'not positive definite '+str(L))
        hasher.update(str((L,M)).encode());n+=1
    print('PASS all radial weights on pairs, kernel through angular degree',d,'blocks',n,
          'matrices SHA-256',hasher.hexdigest(),'seconds',round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':
    from singletons import check as proj
    d=int(sys.argv[1]);proj(d)
    for f in sys.argv[2:]:verify(f,d)
