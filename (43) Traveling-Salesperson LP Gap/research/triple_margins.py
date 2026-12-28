"""Exact 3 by 3 by 3 marginal cone. No polyhedral package is used."""
from functools import lru_cache
from itertools import product
from math import gcd

D = range(3)
CUBE = tuple(product(D, repeat=3))
BASE = tuple(t for t in CUBE if 0 in t)
OTHER = tuple(t for t in CUBE if 0 not in t)


def value(f, i, j, k):
    return (f[i, j, 0] + f[0, j, k] + f[i, 0, k]
            - f[i, 0, 0] - f[0, j, 0] - f[0, 0, k] + f[0, 0, 0])


def split(f):
    # Coefficients supporting the same functional on three pair tables.
    a = tuple(f[i, j, 0] - f[i, 0, 0] + f[0, 0, 0] for i in D for j in D)
    b = tuple(f[0, j, k] - f[0, j, 0] for j in D for k in D)
    c = tuple(f[i, 0, k] - f[0, 0, k] for k in D for i in D)
    for i, j, k in CUBE:
        assert a[3*i+j] + b[3*j+k] + c[3*k+i] == f[i, j, k]
    return a, b, c


@lru_cache(None)
def facets():
    assert len(BASE) == 19 and len(OTHER) == 8
    rays = set()
    for t in BASE:
        f = {u: int(u == t) for u in BASE}
        rays.add(tuple(f[u] for u in BASE) + tuple(value(f, *u) for u in OTHER))
    for p in range(19, 27):
        masks = {r: sum(1 << i for i in range(p) if not r[i]) for r in rays}
        new = {r for r in rays if r[p] >= 0}
        for a in rays:
            if a[p] <= 0:
                continue
            for b in rays:
                if b[p] >= 0:
                    continue
                both = masks[a] & masks[b]
                if both.bit_count() < 17:
                    continue
                if any((w & both) == both and r != a and r != b for r, w in masks.items()):
                    continue
                v = tuple(a[p]*y - b[p]*x for x, y in zip(a, b))
                g = gcd(*v)
                assert g and min(v[:p+1]) >= 0
                new.add(tuple(x//g for x in v))
        rays = new
    assert len(rays) == 207 and all(min(r) >= 0 for r in rays)
    return tuple(split(dict(zip(BASE+OTHER, r))) for r in sorted(rays))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


@lru_cache(None)
def patterns(i):
    # Collect repetitions of the same linear form on just one direction.
    L = [f[i] for f in facets()]
    unique = tuple(sorted(set(L)))
    return unique, tuple(unique.index(x) for x in L)


def minima(i, options):
    assert options and all(len(t) == 9 for t in options)
    forms, ix = patterns(i)
    vals = [min(dot(row, pattern) for row in options) for pattern in forms]
    return tuple(vals[j] for j in ix)


def compatible(a, b, c):
    return min(x+y+z for x, y, z in zip(a, b, c)) >= 0


if __name__ == '__main__':
    print("Marginal cone", len(facets()), "facets, local forms",
          tuple(len(patterns(i)[0]) for i in D))
