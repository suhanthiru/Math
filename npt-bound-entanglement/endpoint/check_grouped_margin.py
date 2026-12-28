"""Exact checks of grouped-margin.md using only the Python standard library."""
from fractions import Fraction as F
from itertools import product
from math import prod

def values(d,T):
    assert F(1,d)<T<=F(1,2)
    return T/(1-T),(d*T-1)/(d-T),F(1,d-1)
def step(d,T,z,y,n):
    Z,rho,_=values(d,T)
    a,b=z/Z,z-y
    c=1-a-b
    assert min(a,b,c)>=0 and Z-z>=T*(Z-y)
    counts=0
    for k in range(n+1):
        # All local swaps commute. Permutation invariance leaves just
        # one spectrum value for every number k of negative swaps.
        target=(1+2*z)**k-rho*(1+2*y)**k
        total=0
        for sets in product(range(3),repeat=n):
            x=sets.count(0)
            m=sets.count(1)
            assert x+(m>0)<=n
            if m:
                D=d**m
                f=(D*rho-1)/(D-rho)
                assert -1<=f<=rho
            weight=a**x*b**m*c**(n-x-m)
            u=sets[:k].count(0)
            v=sets[:k].count(1)
            total+=weight*(1+2*Z)**u*(1-rho*(-1)**v)
        assert total==target>0
        counts+=1
    return counts
def iterate(d,T,t):
    Z,rho,r=values(d,T)
    z=t/(1-t)
    assert 0<=z<Z
    k=0
    while z>r:
        y=max(F(0),Z-(Z-z)/T)
        assert Z-z>=T*(Z-y) and y<z
        z=y
        k+=1
    return k,z,rho**k*(1-z)
if __name__=='__main__':
    assert __debug__
    T=F(543,1579)
    Z,rho,r=values(3,T)
    assert (Z,rho,r)==(F(543,1036),F(25,2097),F(1,2))
    assert (Z-T*(Z-r))/(1+Z-T*(Z-r))==F(1629,4787)
    a=iterate(3,T,F(17,50))
    assert a==(1,F(8924,17919),F(224875,37576143))
    assert a[2]>F(598,100000)
    print('t=17/50',a)
    e=iterate(3,F(1,2),F(9,20))
    assert e==(2,F(3,11),F(8,275))
    print('t=9/20, conditional on source T=1/2',e)
    count=0
    for d,t in ((3,T),(3,F(1,2)),(4,F(2,5)),(8,F(6,47))):
        Z,_,r=values(d,t)
        for n in range(1,7):
            for z,y in ((F(0),F(0)),(Z,Z),(Z-t*(Z-r),r),(Z/2,Z/3),(Z*(1-t),F(0))):
                count+=step(d,t,z,y,n)
    print('exact averaged eigenvalue checks',count)
    print('passed')
