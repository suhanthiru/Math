"""Exact local and global checks for the estimate with independent B.
Run with python -I -B bridge.py. Only Python standard-library integers."""
from itertools import combinations_with_replacement as multisets, product, combinations
from random import Random
from fractions import Fraction as F
rng=Random(1773)
def weighted(G,L,w,u):
    # G missing CC, L_i missing BB
    # for each singleton i in C. Arbitrary nonnegative integer masses.
    I=range(len(w))
    J=range(len(u))
    c=sum(w)
    d=[sum(w[j] for j in I if G[i][j]) for i in I]
    l=[sum(u[j]*u[k] for j,k in product(J,repeat=2) if X[j][k]) for X in L]
    h=e=q=m=W=T=pay=s=0
    for i in I:
        h+=w[i]*l[i]
        e+=w[i]*d[i]
        W+=w[i]*d[i]**2
        for j in I:
            if not G[i][j]:continue
            mx=max(d[i],d[j]);val=min(d[i],d[j])
            m+=w[i]*w[j]*val
            T+=w[i]*w[j]*sum(w[k] for k in I if G[i][k] and G[j][k])
            # largest simultaneous B completion compatible with BB restrictions
            B=0
            for a in range(1<<len(u)):
                S=[k for k in J if (a>>k)&1]
                if all(L[i][k][v] or L[j][k][v] for k in S for v in S):
                    B=max(B,sum(u[k] for k in S))
            assert B*B<=l[i]+l[j]
            assert 2*B*mx<=l[i]+l[j]+mx*mx
            pay+=w[i]*w[j]*F(l[i]+l[j]+mx*mx,2*mx)
            s+=w[i]*w[j]*B
    # use ALL covered CCC triples, a relaxation
    for i,j,k in product(I,repeat=3):
        q+=w[i]*w[j]*w[k]*bool(G[i][j] or G[i][k] or G[j][k])
    assert q==3*c*e-3*W+T
    assert T<=m and e*e<=2*c*m
    assert s<=pay<=h+W-F(m,2)
    assert 6*s+2*q+m<=6*h+6*c*e
def graphs(n):
    I=range(n)
    for sel in range(1<<(n*(n+1)//2)):
        a=[[0]*n for i in I]
        for pos,(i,j) in enumerate(multisets(I,2)):a[i][j]=a[j][i]=(sel>>pos)&1
        yield a
def test():
    for raw in product([0,1],repeat=4):
        # CC omission, two ABC omissions, BCC presence
        f,g,h,r=raw
        if r and not(f or g or h):continue
        assert r<=f+g+h-g*h
    n=0
    for G,U,V in product(graphs(2),repeat=3):
        for w,u in [((1,1),(1,1)),((2,5),(1,4)),((5,3),(7,5))]:
            weighted(G,(U,V),w,u)
            n+=1
    gl={i:list(graphs(i)) for i in range(1,5)}
    for _ in range(4000):
        i,j=rng.randint(1,4),rng.randint(1,4)
        G=rng.choice(gl[i]);L=[rng.choice(gl[j]) for k in range(i)]
        w=[rng.randint(1,8) for k in range(i)]
        u=[rng.randint(1,8) for k in range(j)]
        weighted(G,L,w,u);n+=1
    print("cover and charge cases",n)
    print("All exact checks passed")
if __name__=="__main__":test()
