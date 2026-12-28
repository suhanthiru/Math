"""Exact proof for triples, including binary groups and aligned chains."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import lcm

from triple_corners import allpoints
from triple_margins import D, compatible, facets, minima
from triple_rule import SCALE, base, group, matrix, neutral, special

EXTRA = (12*SCALE, 3*SCALE, 3*SCALE)


def transpose(K):
    return tuple(K[i+3*j] for i in D for j in D)


def margins(K):
    return tuple(sum(K[3*i:3*i+3]) for i in D)


def reverse(K):
    out = []
    for i in D:
        a, b, c = K[i*3:i*3+3]
        assert a % 2 == 0
        out.extend([b+c, a//2, a//2])
    return tuple(out)


def exchange(K):
    return tuple(K[3*i+j] for i in D for j in (1, 0, 2))


def target(z, a, v):
    return a if v == 1 else 1-z-a


def remote(z, a, b, flag):
    for h, k in list(product(D, repeat=2))+[(0, 3), (0, 4), (3, 0), (4, 0)]:
        if flag != 2:
            yield h, k, 0
        if (flag != 1 and h*k and target(z, a, h) == target(z, b, k)):
            yield h, k, 1


@lru_cache(None)
def choices(z, a, b, l, v, flag, limits):
    c = int(flag != 0)
    p = special(z) if flag == 2 else base(z)
    A, q = group(z, a, p, l)
    B, r = group(z, b, p, v)
    out = set()
    for h, k, f in remote(z, a, b, flag):
        H, s = group(z, a, p, h)
        K, t = group(z, b, p, k)
        for limit in range(1+int(limits and z == 1 and (l == v == 0 or h == k == 0))):
            x = matrix(z, a, b, l, v, h, k, c, f, limit)
            y = matrix(z, a, b, h, k, l, v, f, c, limit)
            assert margins(x) == q and margins(transpose(x)) == r
            assert margins(y) == s and margins(transpose(y)) == t
            assert A[0] == H[0] and B[0] == K[0]
            assert all(x[i] == y[i] for i in (0, 4, 5, 7, 8))
            assert (x[3], x[6], x[1], x[2]) == (H[2], H[1], K[2], K[1])
            assert (y[3], y[6], y[1], y[2]) == (A[2], A[1], B[2], B[1])
            out.add(x)
    return tuple(sorted(out))


@lru_cache(None)
def local(i, z, a, b, l, v, flag, flip, flop, limits):
    opts = set()
    for K in choices(z, a, b, l, v, flag, limits):
        if v:
            K = exchange(K)
        if flip:
            K = transpose(reverse(transpose(K)))
        if flop:
            K = reverse(K)
        opts.add(K)
    if not opts:
        return None
    q, r = {(margins(K), margins(transpose(K))) for K in opts}.pop()
    assert all((margins(K), margins(transpose(K))) == (q, r) for K in opts)
    return q, r, minima(i, opts), len(opts)


@lru_cache(None)
def aligned(i, q, r):
    K = neutral(q, r)
    assert margins(K) == q and margins(transpose(K)) == r
    return minima(i, [K])


def certify(m, u, X, rev, raised):
    q = {2: EXTRA} if m == 1 else {}
    data = []
    num = 1
    for i in range(m):
        j = (i+1) % 3
        z, a = X[i][:2]
        assert z == X[j][u[j]]
        b = X[j][1-u[j]]
        flag = int(m == 3 and not any(rev) and sum(u) == 2 and u[i] and u[j])
        left = u[i]*(1+2*int(raised and u[i-1]))
        right = u[j]*(1+2*int(raised and u[(j+1) % 3]))
        # The only group meeting a mixed edge just at its outgoing end is
        # group zero in the cases with fewer than three mixed directions.
        d = local(i, z, a, b, left, right, flag*(1+raised), rev[i] and i == 0 and m < 3, rev[j], not any(rev))
        if d is None:
            assert raised
            return 0
        first, second, vals, count = d
        assert q.setdefault(i, first) == first
        assert q.setdefault(j, second) == second
        data.append(vals)
        num *= count
    for i in range(m, 3):
        data.append(aligned(i, q[i], q[(i+1) % 3]))
    assert compatible(*data), (m, u, X, rev, raised)
    return num


def run():
    assert compatible(*(aligned(i, EXTRA, EXTRA) for i in D))
    counts = Counter()
    systems = Counter()
    den = 1
    for m in (1, 2, 3):
        n = 2 if m == 1 else 3
        for u in product(range(2), repeat=n):
            for P in sorted(allpoints(m, u)):
                den = lcm(den, *(v.denominator for v in P))
                X = tuple(P[i:i+3] for i in range(0, len(P), 3))
                flags = [range(1+int(not u[i] and X[i][0] == 1)) for i in range(n)]
                for rev in product(*flags):
                    for raised in range(1+int(m == 3 and sum(u) == 2 and not any(rev))):
                        number = certify(m, u, X, rev, raised)
                        if number:
                            counts[m] += 1
                            systems[m] += number
    print("Real triples:", len(facets()), "facets, corner denominator", den)
    print("Profiles by mixed count", dict(counts), "systems", dict(systems))
    print("Distinct inputs to interface checker", choices.cache_info().currsize)


if __name__ == "__main__":
    run()
