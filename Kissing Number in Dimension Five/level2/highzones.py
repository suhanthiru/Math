"""Extra zonal matrices from a triangular Casimir recurrence in dimension five.

The recurrence constructs a polynomial with prescribed leading part. The
independent verification in highverify.py uses lower Haar orthogonality.
No assumption about uniqueness of a Casimir eigenspace is necessary there.
"""
from math import gcd,lcm
from pathlib import Path
from fractions import Fraction as Q
from collections import defaultdict
import time,sys,functools
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent/'universal'))
from zones import read_data as published, gram_top

def check(b,t):
    if not b:raise ArithmeticError(t)
def mu(a,b):return a*(a+3)+b*(b+1)
def homogeneous(P,m,x):
    """(m(m+3) - 2 det(T) det(partial) - x) P."""
    H=defaultdict(int)
    for e,v in P.items():
        i,j,k,l=e
        H[e]+=(m*(m+3)-2*(i*l+j*k)-x)*v
        if i*l:H[i-1,j+1,k+1,l-1]+=2*i*l*v
        if j*k:H[i+1,j-1,k-1,l+1]+=2*j*k*v
    return {s:v for s,v in H.items() if v}
def lap(P):
    H=defaultdict(int)
    for e,v in P.items():
        for r,h in enumerate(e):
            if h>=2:H[e[:r]+(h-2,)+e[r+1:]]+=h*(h-1)*v
    return {s:v for s,v in H.items() if v}

def generate_one(a,b,i,j):
    P=gram_top(a-b,b,i,j)
    D=lcm(*(v.denominator for v in P.values()))
    S={e:int(v*D) for e,v in P.items()}
    c=mu(a,b)
    check(not homogeneous(S,a+b,c),'highest part')
    for m in range(a+b-2,-1,-2):
        rhs=lap(S)
        if not rhs:break
        # Apply a polynomial which interpolates 1/(x-c) at the
        # possible eigenvalues. Test the result as an identity.
        v=rhs;A=defaultdict(int)
        for r in range(max(0,m-a),m//2+1):
            y=mu(m-r,r)
            check(c>y,'unexpected eigenvalue')
            t=c-y
            D*=t
            for e in A:A[e]*=t
            for e,f in v.items():A[e]-=f
            v=homogeneous(v,m,y)
            if not v:break
        check(not v,'recurrence exhausted')
        S={e:f for e,f in A.items() if f}
        g=gcd(D,*S.values())
        if g>1:
            S={e:f//g for e,f in S.items()};D//=g
        P.update({e:Q(f,D) for e,f in S.items()})
    return P

def degree(d):
    for b in range(d//2+1):
        a=d-b
        for i in range(b%2,a-b+1,2):
            for j in range(b%2,i+1,2):
                yield (a,b,i,j),generate_one(a,b,i,j)

def read_data(cutoff,low=0):
    P=published(min(cutoff,18)) if low<=18 else {}
    for n in range(max(19,low),cutoff+1):P.update(degree(n))
    return {k:v for k,v in P.items() if sum(k[:2])>=low}

def reference(lo=0,hi=18):
    P=published(min(18,hi))
    start=time.perf_counter()
    for n in range(lo,hi+1):
        cnt=tot=0;scale={}
        for k,p in degree(n):
            cnt+=1;tot+=len(p)
            a,b,i,j=k
            for u,v in p.items():
                check(min(u)>=0 and sum(u)<=n,'degrees')
                r,s,t,w=u
                check(r+t<=a-i and s+w<=b+i and r+s<=a-j and t+w<=b+j,'tensor degrees')
            if n<=18:
                z=P.pop(k)
                u=next(iter(p))
                c=scale.setdefault((a,b),z[u]/p[u])
                check(c>0 and {e:c*v for e,v in p.items()}==z,('comparison',k))
        if n<=18:check(not any(sum(k[:2])==n for k in P),'file coverage')
        print('degree',n,'polynomials',cnt,'nonzero terms',tot,'matches published' if n<=18 else 'generated',
              round(time.perf_counter()-start,2),flush=True)
if __name__=='__main__':reference(*(map(int,sys.argv[1:])))
