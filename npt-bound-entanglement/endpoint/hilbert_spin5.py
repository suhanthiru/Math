"""Candidate dimension of twirled active spin moments. Character arithmetic."""
from fractions import Fraction as F
from math import gcd,factorial,prod
from collections import Counter
from functools import cache

@cache
def parts(n,top=None):
    if n==0:return ((),)
    if top is None:top=n
    return tuple((i,)+v for i in range(min(n,top),0,-1) for v in parts(n-i,i))
@cache
def zpart(p):return prod(factorial(n)*k**n for k,n in Counter(p).items())
@cache
def unitary2(p,adjoint=False):
    r=Counter({0:1})
    for x in p:
        r=Counter({k:r[k-x]+r[k+x] for k in set(i+s*x for i in r for s in [-1,1])})
    return r[2]-r[4] if adjoint else r[0]-r[2]
@cache
def cycle(m,p):
    q=tuple(u//gcd(m,u) for u in p for _ in range(gcd(m,u)))
    return unitary2(tuple(sorted(q)))
@cache
def phys(k,p):
    return sum(F(prod(cycle(i,p) for i in w),zpart(w)) for w in parts(k))
@cache
def rep(k,m,adj=False):
    dim=ex=0
    for a in parts(m):
        for b in parts(m):
            p=tuple(sorted(a+b))
            dim+=unitary2(p,adj)*phys(k,p)/(zpart(a)*zpart(b))
        p=tuple(2*u for u in a)
        ex+=(-1)**((k+1)*m)*unitary2(p,adj)*phys(k,p)/zpart(a)
    assert dim.denominator==ex.denominator==1
    return int(dim),int(ex)
def gauged(k,m):
    d=s=0
    for j in range(min(3,m)+1):
        n=m-j
        a,b=rep(k,n,j in (1,2))
        d+=(-1)**j*a
        s+=b
    assert (d+s)%2==0
    return (d+s)//2,(d-s)//2
if __name__=='__main__':
    for k in range(1,5):
        print('active',k,'ungauged',rep(k,5),'gauge by degree even/odd',[gauged(k,m) for m in range(6)],flush=True)

@cache
def covar(k,m,adj=False):
    if not m:return 0
    ans=0
    for a in parts(m):
        for b in parts(m-1):
            p=tuple(sorted(a+b+(1,)))
            ans+=unitary2(p,adj)*phys(k,p)/(zpart(a)*zpart(b))
    assert ans.denominator==1
    return int(ans)
def qcov(k,m):
    return sum((-1)**i*covar(k,m-i,i in (1,2)) for i in range(min(3,m-1)+1))
def certificate(k=4,d=5):
    assert __debug__
    print('invariant character arithmetic for k',k)
    for m in range(1,d+1):
        s=[int(j in (1,2)) for j in range(min(m,3)+1)]
        u=[rep(k,m-i,y) for i,y in enumerate(s)]
        v=[covar(k,m-i,y) for i,y in enumerate(s)]
        print('degree',m,'input dim and exchange',u,'covariant',v,'quotient even/odd',gauged(k,m),'covariant quotient',qcov(k,m))
    a,b=gauged(k,d);p=qcov(k,d)
    j=p-b
    h=qcov(k,d-1)-sum(gauged(k,d-2))
    print('spin dimensions',a,b,'jets',j,'Euler rank <=',h,'remaining >=',j-h)
    if k==4 and d==5:
        assert (a,b,p,j,h,j-h)==(287,167,2131,1964,208,1756)
if __name__=='__main__':certificate()

