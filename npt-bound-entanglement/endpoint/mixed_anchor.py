"""Exact obstruction on a sector with a specified set of third symbols.
Uses only integer local matrix entries and python-flint. No optimization.
"""
from itertools import product,combinations
from functools import cache
from fractions import Fraction
from flint import fmpq_mat

def check(k,r,extra):
    # The right side on the r spectator sites is always 2. On the left
    # these sites are in the vacuum (0) or in one specified excitation (1).
    # On the k active sites we keep all 3^k column labels for D.
    words=list(product(range(3),repeat=k))
    one=[tuple(int(j==i) for j in range(k)) for i in range(k)]
    empty=(0,)*k
    def pair(i,j):
        return tuple(int(h in (i,j)) for h in range(k))
    @cache
    def m(x,y,z,t):
        a=1
        for i,j,h,l in zip(x,y,z,t):
            a*=2*int(i==h and j==l)-int(i==j and h==l)
            if not a:return 0
        return a
    def d(y,t):
        return sum(m(x,y,z,t) for x in one for z in one)+r*m(empty,y,empty,t)
    B=fmpq_mat([[d(y,t) for t in words] for y in words]).inv()
    @cache
    def row(f,x,y):
        return fmpq_mat([[sum(m(x,y,z,t) for z in (one if not f else [empty])) for t in words]])
    def p(x,y,z,t):
        return m(x,t,z,y)
    def q(a,b):
        f,x,y=a;g,z,t=b
        return ((f==g)*p(x,y,z,t)-(row(f,x,t)*B*row(g,z,y).transpose())[0,0])/(2**k)
    A=[(0,pair(i,j),one[i]) for i in range(k) for j in range(k) if i!=j]
    if extra:
        assert r==1 and k==3
        C=[(1,v,v) for v in one]
        H=[(0,one[i],pair(i,j)) for i in range(k) for j in range(k) if i!=j]
        ls=[C,A,H]
        target=fmpq_mat([[585,-390,126],[-390,390,-714],[126,-714,2886]])/1820
        v=fmpq_mat([[3,5,1]])
    else:
        J=[(0,pair(i,j),one[l]) for i,j in combinations(range(k),2) for l in range(k) if l not in (i,j)]
        C=[(i,v,v) for i in range(1,r+1) for v in one]
        ls=[A,J,C]
        d0=4*k+3*r+4
        a0=k-1
        t0=k-2
        target=fmpq_mat([[r*a0,-2*a0*t0,-r*a0],[-2*a0*t0,a0*t0*d0,0],[-r*a0,0,k*r]])*(2*k)/((2*k+r)*2**k)
        v=fmpq_mat([[k*d0,2*k,(k-1)*d0]])
    G=fmpq_mat([[sum(q(a,b) for a in x for b in y) for y in ls] for x in ls])
    assert G==target
    value=(v*G*v.transpose())[0,0]
    print('k',k,'r',r,'extra',extra,'D dimension',B.nrows(),'test',value)
    if extra:assert value*1820==-183
    else:assert (value<0)==(4*k*(k-2)>r*(4*k+3*r+4))
    return value

if __name__=='__main__':
    assert __debug__
    check(3,1,True)
    for k,r in [(3,1),(4,1),(4,2),(5,2),(5,1)]:
        check(k,r,False)
