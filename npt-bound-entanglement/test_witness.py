"""Exact cross-check of conventions using sparse Gaussian integer matrices."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

# Gaussian integers are represented as (real, imaginary), both Python ints.
zero=(0,0)


def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def trace_profile(C,k):
    result=[0]*(k+1)
    for j in range(k+1):
        for slots in combinations(range(k),j):
            traced={}
            for (i,l),v in C.items():
                if all(i[s]==l[s] for s in slots):
                    key=tuple((i[s],l[s]) for s in range(k) if s not in slots)
                    traced[key]=add(v,traced.get(key,zero))
            result[j]+=sum(a*a+b*b for a,b in traced.values())
    return result


def quadratic(C,t,k):
    # Literal product of the matrix entries of I - t |Omega><Omega|.
    return sum((v[0]*w[0]+v[1]*w[1])*prod(
        int(i[s]==a[s] and j[s]==b[s])-t*int(i[s]==j[s] and a[s]==b[s])
        for s in range(k))
        for (i,j),v in C.items() for (a,b),w in C.items())


def check(C,k):
    coeff=trace_profile(C,k)
    for t in [Q(-1),Q(0),Q(1,3),Q(4979,10000),Q(311195173,625000000),Q(1,2),Q(3,5)]:
        assert sum(value*(-t)**j for j,value in enumerate(coeff))==quadratic(C,t,k)
    return coeff


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for k in range(1,5):
        C={((i,)+(0,)*(k-1),(i,)+(1,)*(k-1)):(1,0) for i in (0,1)}
        assert check(C,k)==[2,4]+[0]*(k-1)
        # Two nonorthogonal complex outer products, with overlapping support.
        E={}
        for a in range(2):
            row={tuple((v+s*a)%3 for s in range(k)):(1+v,a-v) for v in range(3)}
            col={tuple((v+a*s*s)%3 for s in range(k)):(a+v,1-2*v) for v in range(3)}
            for i,j in product(row,col):
                E[i,j]=add(E.get((i,j),zero),mul(row[i],col[j]))
        check(E,k)
    print('EXACT WITNESS TESTS PASS (1 to 4 copies, 7 parameters)')


if __name__=='__main__':
    main()
