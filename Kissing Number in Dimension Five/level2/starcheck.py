"""Exact feasibility/separation for the first three moments of cap counts.

Independent of profiles.py.  Use Python integer binomial coefficients and
Gram dot products stored as exact dyadics. No linear programming is run here.
"""
from itertools import combinations
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
from hashlib import sha256
from math import comb
import sys,json

def demand(v,msg):
    if not v:raise ArithmeticError(msg)
def integer_data(v):
    demand(v.dtype==np.float64,'binary64')
    L=[float(a).as_integer_ratio() for a in v.flat]
    D=max((d for k,d in L),default=1)
    return D,[i*(D//d) for i,d in L]
def testprofile(M,T):
    if len(M)>5:return False
    u=[int(T[j]) for j in M]
    # Test the ellipsoid by direct expansion of the quadratic on a simplex.
    K=len(u)+1
    return 2*sum((a-b)**2 for a,b in combinations([0]+u,2)) <= K*256**2

def evaluate(X,w,L,N):
    demand(182<=L[0] and L[-1]<=256 and all(isinstance(x,int) for x in L)
           and all(a<b for a,b in zip(L,L[1:])),'thresholds')
    D,x=integer_data(X);W,m=integer_data(w)
    demand(X.shape==(len(w),6) and w.ndim==1 and min(m)>=0 and sum(m)>0,'input')
    bins={p:sum(-256*p>=t*D for t in L)-1 for p in set(x)}
    E=list(combinations(range(4),2))
    A=Counter()
    for h,z in enumerate(m):
        G=[[] for _ in range(4)]
        for (a,b),s in zip(E,x[6*h:6*h+6]):
            if bins[s]>=0:G[a].append(bins[s]);G[b].append(bins[s])
        for q in G:
            q.sort()
            demand(testprofile(q,L),'impossible observed cap')
            for k in range(len(q)+1):
                r,rem=divmod(3*comb(N-1,k),comb(3,k))
                demand(not rem,'integer normalization')
                for p in combinations(q,k):A[p]+=z*r
    demand(A[()]==12*sum(m),'total')
    return A,W

def fit(X,w,L,N,H,b):
    A,W=evaluate(X,w,L,N)
    Z,weights=integer_data(b)
    R={k:v*Z for k,v in A.items()}
    demand(H.shape==(len(b),5) and b.ndim==1 and H.dtype.kind=='i','profile array')
    probabilities=Counter()
    def charge(m,z):
        demand(tuple(sorted(m))==m and (not m or (min(m)>=0 and max(m)<len(L))),'indices')
        demand(testprofile(m,L),'invalid extrapolation')
        demand(z>=0,('negative profile',m,z))
        probabilities[m]+=z
        for j in range(min(len(m)+1,4)):
            for t in combinations(m,j):R[t]=R.get(t,0)-z
    for row,z in zip(H,weights):
        m=tuple(int(v) for v in row if v!=-1)
        demand(len(m) in (4,5),'higher profile')
        charge(m,12*W*z)
    # Triangular elimination in decreasing order, no inversion formula.
    for j in range(3,-1,-1):
        for m in [m for m in R if len(m)==j]:charge(m,R[m])
    d=A[()]*Z
    demand(not any(R.values()) and sum(probabilities.values())==d,'mass balance')
    for t,observed in A.items():
        rebuilt=sum(b*sum(y==t for y in combinations(m,len(t))) for m,b in probabilities.items())
        demand(rebuilt==observed*Z,'moment mismatch')
    print('admissible profiles with nonzero mass',Counter(len(m) for m,z in probabilities.items() if z))
    print('minimum positive probability',Q(min(v for v in probabilities.values() if v),d))
    print('PASS exact binned factorial moments of orders zero through three')
    return probabilities

def cert(X,w,N,fn):
    data=json.loads(Path(fn).read_text(encoding='utf-8-sig'))
    L=data['levels']
    A,W=evaluate(X,w,L,N)
    c={tuple(m):z for m,z in data['coefficients']}
    demand(all(type(z)==int and len(m)<=3 for m,z in c.items()),'integer test')
    seen=Counter()
    def traverse(m):
        if not testprofile(m,L):
            return
        value=sum(c.get(t,0) for k in range(4) for t in combinations(m,k))
        demand(value>=0,('invalid cut',m,value))
        seen[len(m)]+=1
        if len(m)<5:
            for j in range(m[-1] if m else 0,len(L)):
                traverse((*m,j))
    traverse(())
    value=Q(sum(z*A.get(m,0) for m,z in c.items()),A[()])
    print('profiles checked',seen,'exact expectation',value,'=',float(value))
    return value

def main():
    path=Path(sys.argv[1])
    print('sha256',sha256(path.read_bytes()).hexdigest())
    with np.load(path,allow_pickle=False) as f:
        N=f['N'].item();demand(type(N)==int and N==43,'size')
        X=f['x4'];w=f['w']
        if len(sys.argv)==2:
            demand(f['levels'].dtype.kind=='i','bins')
            fit(X,w,list(map(int,f['levels'])),N,f['patterns'],f['profile_weights'])
        else:
            value=cert(X,w,N,sys.argv[2])
            demand(value<0 if 'negative' in sys.argv[3:] else value>=0,'sign')
            print('PASS profile inequality')
if __name__=='__main__':main()
