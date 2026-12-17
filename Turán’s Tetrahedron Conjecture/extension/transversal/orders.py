"""Exact counting tests for pair ordering in orders.tex. Python 3, no solvers."""
from itertools import combinations,combinations_with_replacement as multis,product
from fractions import Fraction as F
from collections import Counter
from math import factorial

def local():
    P=list(combinations(range(4),2))
    T=list(combinations(range(4),3))
    middle=((0,1),(2,3))
    A=[a for a in P if a not in middle]
    count=0
    for g in product((0,1),repeat=4):
        G=set(middle)|{p for p,m in zip(A,g) if m}
        k=[sum(p in G for p in combinations(t,2)) for t in T]
        for h in product((0,1),repeat=4):
            if all(h):continue
            fee=sum((1-x)*F(v<3,v) for v,x in zip(k,h))
            t=sum(x and v==3 for v,x in zip(k,h))
            assert fee+F(sum(g),2)-1>=F(t,3),(g,k,h)
            count+=1
    print('matching flags',count)

def powerset(n,k):
    for bits in product((0,1),repeat=len(list(multis(range(n),k)))):
        yield {p for p,m in zip(multis(range(n),k),bits) if m}
def quad(w,G,H):
    V=range(len(w));S=sum(w)
    edges=[(i,j,w[i]*w[j]) for i,j in product(V,repeat=2) if tuple(sorted((i,j))) in G]
    d=[sum(w[j] for i,j,_ in edges if i==k) for k in V]
    e=sum(z for _,_,z in edges)
    if not e:return
    q=3*S*e
    tri=0;td=0
    for i,j,k in product(V,repeat=3):
        if tuple(sorted((i,j,k))) not in H:continue
        z=w[i]*w[j]*w[k];q-=z
        if all(tuple(sorted(a)) in G for a in combinations((i,j,k),2)):
            tri+=z;td+=d[i]*z
    C=max(d)
    Z=Counter()
    for i,j,x in edges:Z[max(d[i],d[j])]+=x
    a=b=F(0)
    for r,z in sorted(Z.items()):
        a+=F(r*z,2)+F((2*b+z)*z,4*r)
        b+=z
    assert 4*e**3<=9*a*a
    assert F(q,3)>=a-F(tri,3)+F(td,3*C)
    assert (27*q)**2>=48**2*e**3
    if tri==0:assert q*q>=4*e**3

def allsmall():
    n=3
    ok=[H for H in powerset(n,3) if all(any(t not in H for t in combinations(a,3)) for a in multis(range(n),4))]
    cnt=0
    for G in powerset(n,2):
        if not G:continue
        for H in ok:
            if not all(any(p in G for p in combinations(t,2)) for t in H):continue
            for w in ((1,1,1),(1,2,4),(2,3,9),(1,3,20)):
                quad(w,G,H);cnt+=1
    print('weighted graphs and covers, n=3',cnt)

def sharp():
    # Weights in units of 1/(2n), with n centres followed by n leaf classes.
    for n in range(1,13):
        w=[2]*n+[2*i+1 for i in range(n)]
        G={(i,n+i) for i in range(n)}
        H=set()
        for t in multis(range(2*n),3):
            i,j,k=t
            if i<n<=j and n+i in (j,k) or i<j<n and k==n+j:H.add(t)
        assert all(any(p in G for p in combinations(t,2)) for t in H)
        assert all(any(t not in H for t in combinations(a,3)) for a in multis(range(2*n),4))
        quad(w,G,H)
        e=2*sum(w[i]*w[j] for i,j in G);assert e==(2*n)**2
        m=sum(w[i]*w[j]*w[k]*(6 if i<j<k else 3) for i,j,k in H)
        assert F(3*sum(w)*e-m,3*(2*n)**3)==F(2,3)+F(1,2*n)+F(1,12*n*n)
    print('ordered stars through n=12')
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    local();allsmall();sharp()
