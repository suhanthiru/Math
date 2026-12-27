"""Second exact check of the pair theorem, separate from pairs.py.

Build M directly in dimensions 3 and 2. Fraction-free inversion gives
the common determinant for R. Use the recorded order of the independent
pivots, checking signs again by a triangular power substitution.
"""
from flint import fmpz_mpoly_ctx
from itertools import product
from functools import reduce
from math import comb
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
C=fmpz_mpoly_ctx.get(('b','c'))
b,c=C.gens()
one=b**0
zero=b*0


def div(a,d):
    q,r=divmod(a,d)
    assert r==0
    return q


def inverse(D):
    n=len(D)
    X=[list(row)+[one*(i==j) for j in range(n)] for i,row in enumerate(D)]
    last=one
    for i in range(n):
        pivot=X[i][i]
        assert min(pivot.coeffs())>0
        for j in range(n):
            if j!=i:
                X[j]=[div(pivot*v-X[j][i]*w,last) for v,w in zip(X[j],X[i])]
        last=pivot
    assert all(X[i][j]==last*(i==j) for i,j in product(range(n),repeat=2))
    return last,[row[n:] for row in X]


def build(d):
    # Direct integer M, and R prior to partial transposition.
    h=d*d
    def g(i,j,k,l):
        return 2*(i==k and j==l)-(i==j and k==l)
    def m(i,j,k,l):
        return g(i//d,j//d,k//d,l//d)*g(i%d,j%d,k%d,l%d)
    a=[one,b,c][:d]
    def idx(v):
        return v*(d+1)
    def t(i,j,l):
        return sum(z*m(i,j,idx(v),l) for v,z in enumerate(a))
    X=[[t(i,j,l) for l in range(h)] for i,j in product(range(h),repeat=2)]
    D=[[sum(z*X[idx(v)*h+j][l] for v,z in enumerate(a)) for l in range(h)] for j in range(h)]
    det,U=inverse(D)
    Y=[[sum(r[v]*U[v][l] for v in range(h)) for l in range(h)] for r in X]
    def r(i,j,k,l):
        return sum(u*v for u,v in zip(Y[i*h+j], X[k*h+l]))
    return det,m,r


# A different positivity test using binomial coefficients. Map b^r=s,
# c^r=st, then multiply through by (1+u)^N (1+v)^M for
# s=u/(1+u), t=v/(1+v).
def certify(poly):
    if min(poly.coeffs())>0:
        return
    E=poly.to_dict()
    lo=min(i for i,j in E)
    low=min(j for i,j in E)
    r=2 if all((i-lo)%2==0 and (j-low)%2==0 for i,j in E) else 1
    F={((i-lo+j-low)//r,(j-low)//r):int(z) for (i,j),z in E.items()}
    N=max(i for i,j in F)
    M=max(j for i,j in F)
    A=[[0]*(M+1) for _ in range(N+1)]
    for (i,j),z in F.items():
        for k in range(i,N+1):
            A[k][j]+=z*comb(N-i,k-i)
    for row in A:
        if min(row)>=0:
            continue
        for l in range(M+1):
            assert sum(row[j]*comb(M-j,l-j) for j in range(l+1))>=0


def audit():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    data=json.loads((ROOT/'pair_product.json').read_text())
    D,m,r=build(3)
    E,n,t=build(2)
    # Convert a pair index in dimension 3 to one in dimension 2.
    translate={0:0,1:1,3:2,4:3}
    def entry(row,col,sign):
        k,j=divmod(row,9)
        i,l=divmod(col,9)
        a=4*E*(D*m(i,j,k,l)+sign*r(i,j,k,l))
        if all(z in translate for z in (i,j,k,l)):
            v=[translate[z] for z in (i,j,k,l)]
            a+=sign*D*(E*n(*v)-t(*v))
        return a
    for sign,key in [(-1,'P-K'),(1,'P+K')]:
        B=[[entry(i,j,sign) for j in range(81)] for i in range(81)]
        assert all(B[i][j]==B[j][i] for i,j in product(range(81),repeat=2))
        assert sorted(i for block in data[key] for i in block['indices'])==list(range(81))
        rank=0
        for block in data[key]:
            ids=block['indices']
            assert all(not B[i][j] for i in ids for j in range(81) if j not in ids)
            A=[[B[i][j] for j in ids] for i in ids]
            # Bareiss diagonal pivots are the leading principal minors.
            den=one
            for z,_,_ in block['pivots']:
                A[z],A[0]=A[0],A[z]
                for row in A:
                    row[z],row[0]=row[0],row[z]
                pivot=A[0][0]
                assert pivot
                certify(pivot)
                rank+=1
                A=[[div(pivot*u-row[0]*v,den) for u,v in zip(row[1:],A[0][1:])] for row in A[1:]]
                den=pivot
            assert not any(val for row in A for val in row)
        print(key, 'verified, rank',rank,flush=True)
        assert rank==(72 if sign==-1 else 81)
    print('PAIR AUDIT PASS')


if __name__=='__main__':
    audit()
