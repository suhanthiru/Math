"""Exact sharpness family for the common reserve and independent walk laws."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product

def stress(w):
    t=1-w/2;u=(7*w-4)/6;v=2*(1-w)/3
    x={(i,j):t for i,j in combinations(range(3),2)}
    x.update({(3+i,3+j):u for i,j in combinations(range(3),2)})
    x.update({(i,3+i):w for i in range(3)})
    x.update({(i,j):v for i in range(3,6)for j in range(6,11)})
    x.update({tuple(sorted((i+6,(i+1)%5+6))):w for i in range(5)})
    return x

# Disjoint circuits (a length-two string means two copies), then bridges
# each added twice. Last three entries are Bernstein coefficients.
DATA = """
012546A93,78   37      5/36   1/9    0
012546A983     37      1/18   0      0
01256A9873     14      13/48  17/60  13/45
01256A9483     37      1/144  0      0
12,3456A987    03,14   0      1/60   1/75
12,36A94857    01,03   1/48   0      0
12534,6789A    01,36   0      1/24   0
12534,6789A    03,36   0      1/120  26/225
12536A984      01,37   13/48  0      0
12536A984      01,67   1/24   19/90  0
12536A94,78    01,37   0      1/18   1/5
1256A9874      01,03   0      0      1/225
03,1256A984    01,37   1/12   1/10   3/25
012,456A987    03,14   0      0      8/225
012,46A9857    03,14   1/16   1/20   1/225
012546A93      67,78   7/144  11/90  49/225
"""


def target(w):
    values = {}
    for e, t in stress(w).items():
        d = max(F(0), 2*t-1)**2
        values[e] = ((8*t-2*d)/9, d/9, 2*t/9)
    return values


def edges(word):
    row = Counter()
    for s in word.split(","):
        p = [int(i, 11) for i in s]
        for e in zip(p, p[1:]+p[:1]):
            row[tuple(sorted(e))] += 1
    return row


def rows():
    for s in DATA.strip().splitlines():
        a, b, *coeff = s.split()
        p = tuple(map(F, coeff))
        assert len(p) == 3 and min(p) >= 0
        core = edges(a)
        add = edges(b)
        assert all(x == 2 for x in add.values())
        for v in range(11):
            assert sum(k for e, k in core.items() if v in e) in (0, 2)
        walk = core+add
        assert max(walk.values()) <= 2
        seen = {0}
        for _ in range(10):
            for e in walk:
                if seen.intersection(e):
                    seen.update(e)
        assert len(seen) == 11
        for perm, r, sign in product(permutations(range(3)), range(5), (-1, 1)):
            pi = perm+tuple(x+3 for x in perm)+tuple(6+(r+sign*i) % 5 for i in range(5))
            give = {}
            for e, k in walk.items():
                key = tuple(sorted(pi[j] for j in e))
                give[key] = (int(core[e] == 1), int(core[e] == 2), add[e]//2)
            yield give, tuple(x/60 for x in p)


def run():
    lo, mid, hi = F(3, 4), F(31, 40), F(4, 5)
    for w in (lo, hi):
        x = stress(w)
        assert min(x.values()) > 0 and max(x.values()) == w
        assert all(sum(t for e, t in x.items() if i in e) == 2 for i in range(11))
        for mask in range(1, 1 << 10):
            assert sum(t for (i, j), t in x.items() if (mask >> i ^ mask >> j) & 1) >= 2
        assert all((t-F(1, 2))*(stress(mid)[e]-F(1, 2)) > 0 for e, t in x.items())
    L, M, H = map(target, (lo, mid, hi))
    cap = {e: (L[e], tuple(2*b-(a+c)/2 for a, b, c in zip(L[e], M[e], H[e])), H[e])
           for e in L}
    acc = Counter()
    mass = [F(0)]*3
    count = 0
    for G, p in rows():
        assert G.keys() <= cap.keys()
        count += 1
        for k, r in enumerate(p):
            mass[k] += r
            for e, values in G.items():
                for i, x in enumerate(values):
                    acc[e, k, i] += r*x
    assert mass == [1, 1, 1]
    for e, k, i in product(cap, range(3), range(3)):
        if i < 2:
            assert acc[e, k, i] == cap[e][k][i]
        else:
            assert acc[e, k, i] <= cap[e][k][i]
    print("Common reserve obstruction, cuts per endpoint", 1023,
          "walk images", count, "weights", mass)


if __name__ == "__main__":
    run()
