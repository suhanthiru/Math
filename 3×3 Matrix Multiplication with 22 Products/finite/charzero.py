"""Exact ranks over Q and C of fourteen specified 0/1 input pencils.

Uses only Python 3.10+ standard library. These are individual examples,
not orbit representatives for any classification in characteristic zero.
Run without -O, as proof checks use assertions.
"""
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import json

def mat(mask):
    return [[(mask >> (3*i+j)) & 1 for j in range(3)] for i in range(3)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def add(A, B, c=1):
    return [[x+c*y for x, y in zip(a, b)] for a, b in zip(A, B)]


def mul(A, B):
    return [[sum(x*y for x, y in zip(a, b)) for b in zip(*B)] for a in A]


def rref(A):
    M = [[F(z) for z in row] for row in A]
    r = 0
    for j in range(len(M[0])):
        pivot = next((i for i in range(r, len(M)) if M[i][j]), None)
        if pivot is None:
            continue
        M[r], M[pivot] = M[pivot], M[r]
        M[r] = [x/M[r][j] for x in M[r]]
        for i in range(len(M)):
            if i != r:
                M[i] = [a-M[i][j]*b for a, b in zip(M[i], M[r])]
        r += 1
    return r, M


def rk(A):
    return rref(A)[0]


def det(A):
    n = len(A)
    total = 0
    for p in permutations(range(n)):
        term = 1
        for i, j in enumerate(p):
            term *= A[i][j]
            term *= (-1)**sum(k > j for k in p[:i])
        total += term
    return total


# Input masks are the first two entries of each binary representative triple.
# When supplied, X, A-X and B-X certify an upper bound by rank factorization.
singular_X = {(1,2):0, (17,1):1, (20,21):20,
              (10,20):18, (10,68):0, (10,258):2}


def singular(a, b):
    M, N = mat(a), mat(b)
    X = mat(singular_X[a,b])
    upper = rk(X)+rk(add(M,X,-1))+rk(add(N,X,-1))
    def horiz(A,B):
        return rk([x+y for x, y in zip(A, B)])
    # Choose a subspace J spanned by some columns in the domain.
    lower, arg = 0, None
    for J in range(8):
        A, B = [[[x*(J>>i & 1) for i, x in enumerate(row)]
                 for row in T] for T in (M,N)]
        v = horiz(M,N)-horiz(A,B)+rk(A+B)
        if v > lower:
            lower, arg = v, J
    assert lower == upper
    return dict(A=a, B=b, X=singular_X[a,b], restriction_columns=arg,
                Q=3*lower, C=3*lower)


# (dimension before tripling, eigenvalue for Jordan test or None,
#  one-copy K-D rank perturbation specified by a 3x3 mask).
regular = {(10,11):(2,1,8), (84,85):(3,1,64), (161,160):(3,None,0),
           (10,19):(2,None,27), (84,94):(3,1,-32), (106,10):(3,0,64),
           (275,281):(3,None,-2), (84,163):(3,None,64)}

# If indicated the characteristic polynomial equals the given factor
# times the product of the listed linear factors. Coefficients are ascending.
extension = {(10,19):([-1,-1,1],[]), (275,281):([1,-1,1],[1]),
             (84,163):([-1,-1,0,1],[])}


def square(a,b):
    n, lam, correction = regular[a,b]
    def truncate(mask):
        A = mat(mask)
        assert all(not A[i][j] for i in range(3) for j in range(3)
                   if i>=n or j>=n)
        return [r[:n] for r in A[:n]]
    A, B = truncate(a), truncate(b)
    assert rk(A) == n
    K = [r[n:] for r in rref([u+v for u,v in zip(A,B)])[1]]
    assert mul(A,K) == B
    D = add(K,truncate(abs(correction)), -1 if correction>0 else 1)
    eigen = {t: n-rk(add(D,eye(n),-t)) for t in range(-4,5)}
    assert sum(eigen.values()) == n
    upper = n+rk(add(K,D,-1))
    lower = n
    if lam is not None:
        L = add(K,eye(n),-lam)
        lower += rk(L)-rk(mul(L,L))
    info = dict(A=a,B=b,n=n,K=K,D=D,
                eigenvalues=[t for t,m in eigen.items() for _ in range(m)])
    if (a,b) in extension:
        assert lam is None
        poly, linear = extension[a,b]
        assert len(poly)-1+len(linear) == n
        def f(t):
            return sum(c*t**k for k,c in enumerate(poly))
        # A monic quadratic/cubic with constant +/-1 and no root +/-1
        # is irreducible over Q. In characteristic zero it is separable.
        assert len(poly) in (3,4) and abs(poly[0])==1 and poly[-1]==1
        assert f(1)*f(-1)!=0 and len(set(linear))==len(linear)
        for t in range(n+1):
            value = f(t)
            for x in linear:
                value *= t-x
            assert value == det(add([[t*c for c in r] for r in eye(n)],K,-1))
        assert upper == n+1
        info.update(irreducible=poly,linear_roots=linear,Q=3*upper,C=3*n)
    else:
        assert lower == upper
        info.update(jordan_at=lam,Q=3*upper,C=3*upper)
    return info


def main():
    import sys
    if not __debug__:
        sys.exit("Run without -O")
    source = json.loads(Path(__file__).with_name('pencil.json').read_text())
    assert len(source)==14
    assert {tuple(r['triple'][:2]) for r in source} == singular_X.keys() | regular.keys()
    for entry in source:
        a,b = entry['triple'][:2]
        res = singular(a,b) if (a,b) in singular_X else square(a,b)
        print(json.dumps(dict(F2=entry['value'],**res),default=str))


if __name__ == '__main__':
    main()
