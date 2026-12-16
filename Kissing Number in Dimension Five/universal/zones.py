"""Exact Stiefel projection check on the zonal polynomial data of Tomar v3."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, factorial as fac, lcm, prod
from pathlib import Path
import re
import tarfile

HERE = Path(__file__).resolve().parent
ZONAL = '4f51a18c0d7f731861eb80443ba5e2d93a2cfb1d3692f173f4d2476111b7b824'


def require(test, *reason):
    if not test:
        raise ValueError(reason)


def read_data(cutoff):
    path = HERE / 'zonal_5.tgz'
    require(sha256(path.read_bytes()).hexdigest() == ZONAL, "zonal archive digest")
    polys = {}
    with tarfile.open(path) as archive:
        for mem in archive:
            if not mem.isfile():
                continue
            tag = re.fullmatch(r'cache/zonalstore/5/pol-5-2-\[(\d+), (\d+)\]-(\d+)-(\d+)\.txt', mem.name)
            require(tag, mem.name)
            key = tuple(map(int, tag.groups()))
            if sum(key[:2]) > cutoff:
                continue
            require(key not in polys, key)
            f = polys[key] = {}
            for line in archive.extractfile(mem):
                a, b, c, d, coeff = line.decode('ascii').split()
                e = tuple(map(int, (a, b, c, d)))
                require(min(e) >= 0 and e not in f, e, key)
                f[e] = Q(coeff.replace('//', '/'))
    return polys


def gram_top(r, s, i, j):
    """det(H)^s times the Gram entry of two symmetrized tensors of order r."""
    out = defaultdict(Q)
    for k in range(max(0, i+j-r), min(i,j)+1):
        # Overlap of a fixed i-subset and a uniform j-subset.
        w = Q(comb(i,k)*comb(r-i,j-k), comb(r,j))
        for h in range(s+1):
            e = r-i-j+k+s-h, i-k+h, j-k+h, k+s-h
            out[e] += w * (-1)**h * comb(s,h)
    return {e: t for e,t in out.items() if t}


def double_factorial(m):
    return prod(range(m,0,-2))


@cache
def sphere(p, q):
    """First two coordinates of a uniform point of S^4."""
    if p%2 or q%2:
        return Q(0)
    return Q(double_factorial(p-1)*double_factorial(q-1), prod(range(5, 5+p+q, 2)))


@cache
def stiefel(a,b,c,d):
    """Moments E[u1^a u2^b v1^c v2^d], with v uniform on S^3 in u-perp."""
    if (c+d)%2 or (a+c)%2 or (b+d)%2:
        return Q(0)
    out = Q(0)
    for k in range(c%2,min(c,d)+1,2):
        p, q = (c-k)//2, (d-k)//2
        mult = fac(c)*fac(d)//(fac(p)*fac(q)*fac(k)*2**(p+q))
        for x,y in product(range(p+1), range(q+1)):
            out += (mult * (-1)**(k+x+y) * comb(p,x) * comb(q,y)
                    * sphere(a+k+2*x, b+k+2*y))
    return out / prod(range(4,4+c+d,2))


def monomials(d):
    for a in range(d+1):
        for b in range(d+1-a):
            for c in range(d+1-a-b):
                yield (a,b,c,d-a-b-c)


def check_orthogonality(poly, deg, parity, key):
    # All nonzero terms have the specified row and column degree parities.
    # A mismatching test monomial integrates to zero by a sign flip.
    den = lcm(*(v.denominator for v in poly.values()))
    entries = [(e, int(v*den)) for e,v in poly.items()]
    n = 0
    for t in tests(deg, parity):
        a,b,c,d = t
        tot = sum(w * weight(a+i,b+j,c+k,d+l) for (i,j,k,l),w in entries)
        require(tot == 0, "moment", key, t, tot)
        n += 1
    return n


def sign_pattern(e):
    a,b,c,d = e
    return ((a+b)%2,(c+d)%2,(a+c)%2,(b+d)%2)


@cache
def tests(deg, parity):
    return [e for d in range(deg) for e in monomials(d) if sign_pattern(e)==parity]


@cache
def weight(a,b,c,d):
    # A common denominator for products of sphere moments of total degree <= 36.
    x = stiefel(a,b,c,d) * fac(42)
    require(x.denominator == 1, a,b,c,d)
    return x.numerator


def main(cutoff=14):
    polynomials = read_data(cutoff)
    npart = nfile = nmom = nterms = 0
    for deg in range(cutoff+1):
        for s in range(deg//2+1):
            r = deg-2*s
            indices = range(s%2, r+1, 2)
            if not indices:
                continue
            npart += 1
            factor = None
            for i in indices:
                for j in indices:
                    if j > i:
                        continue
                    key = (r+s,s,i,j)
                    p = polynomials.pop(key)
                    require(p, key)
                    top = gram_top(r,s,i,j)
                    if factor is None:
                        e = next(iter(top))
                        factor = p[e]/top[e]
                        require(factor > 0, "leading scale",key)
                    high = {e:v for e,v in p.items() if sum(e)>=deg}
                    require(high == {e:v*factor for e,v in top.items()}, "top part", key)
                    parity = (deg%2,0,deg%2,0)
                    for (a,b,c,d),v in p.items():
                        require(v and sign_pattern((a,b,c,d))==parity, key, a,b,c,d)
                        require(a+c<=r+s-i and b+d<=s+i and a+b<=r+s-j and c+d<=s+j,
                                "multidegrees", key, a,b,c,d)
                        if i==j:
                            require(v==p[(a,c,b,d)], "symmetry", key)
                    nmom += check_orthogonality(p,deg,parity,key)
                    nfile += 1
                    nterms += len(p)
    require(not polynomials, "extra files", len(polynomials))
    print(f"PASS |lambda| <= {cutoff}, {npart} partitions, {nfile} files, {nterms} terms, "
          f"{nmom} lower moments after parity filtering")


if __name__ == "__main__":
    import sys
    main(int(sys.argv[1]) if len(sys.argv)>1 else 14)
