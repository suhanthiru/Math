"""Slot equations for trivalent trees. Exact rank and section checks."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
from random import Random
from check_path_completion import graph, route, linkset, rank


def rows(n, tree, E):
    A = graph(n, tree)
    P = [route(A, i, j) for i, j in E]
    U = [linkset(p) for p in P]
    cuts = [[int((a, b) in s) for s in U]
            for a in A for b in A[a] if a < b]
    G = {a: [b for b in A[a] if b >= n] for a in A if a >= n}
    root = next(a for a in G if len(G[a]) == 1)
    slots, fixed, turns = [], [], []
    for a, N in G.items():
        leaves = [i for i in A[a] if i < n]
        if len(N) == 1:
            fixed.append([int(len(p) == 3 and p[1] == a) for p in P])
            for v in leaves:
                slots.append([int(v in p and N[0] in p) for p in P])
        elif len(N) == 2:
            v, = leaves
            for b in N:
                slots.append([int(v in p and b in p) for p in P])
        else:
            parent = route(G, a, root)[1]
            b, c = set(N)-{parent}
            turns.append([int(b in p and c in p) for p in P])
    for i in range(len(E)):
        assert sum(v[i] for v in slots) + 2*sum(v[i] for v in fixed) == 2
    return cuts, fixed, slots, turns


def random_tree(n, rng):
    L = list(range(1, n))
    while len(L) > 1:
        a = L.pop(rng.randrange(len(L)))
        b = L.pop(rng.randrange(len(L)))
        L.append((a, b))
    return L[0]


def verify_rows():
    rng = Random(152)
    freq = Counter()
    for n in range(4, 17):
        for _ in range(4):
            T = random_tree(n, rng)
            E = list(combinations(range(n), 2))
            C, D, S, K = rows(n, T, E)
            b = len(K)
            assert len(D) == b+2
            L = [r+[2] for r in C]
            R = [r+[1] for r in D+S+K[:-1]]
            assert rank(L) == rank(R) == rank(L+R) == 2*n-3
            freq[b] += 1
    print("Augmented row spaces by branch count", dict(freq))


def by_section():
    half = (F(0), F(1, 2), F(1))
    for lo, hi in product((0, F(1, 2)), (F(3, 2), 2)):
        t = F(1-lo, hi-lo)
        D = 4 if t == F(1, 2) else 3
        for x, y in product(half, repeat=2):
            if lo == 0 and x == F(1, 2) or hi == 2 and y == F(1, 2):
                continue
            w = (1-t)*x+t*y
            assert (D*w).denominator == 1
        print("Crossing endpoints", lo, hi, "upper coefficient", t)


def examples():
    E = [tuple(map(int, s)) for s in "02 04 06 13 15 17 23 27 36 46 47 56 57".split()]
    X = list(map(int, "3213212111331"))
    J = [tuple(map(int, s)) for s in "02 07 08 12 13 18 23 34 37 45 47 56 58 67 68".split()]
    Y = list(map(int, "422224231413141"))
    Z = {e: 2*t for e, t in zip(E, X) if 1 not in e}
    Z.update({(1, 8): 6, (9, 10): 6, (1, 9): 3, (8, 10): 3, (1, 3): 3,
              (3, 9): 3, (5, 8): 3, (5, 10): 1, (7, 10): 2})
    for n, T, links, w, d, b in [
        (8, (2, ((4, 7), ((1, 3), (5, 6)))), E, X, 3, 2),
        (9, (2, ((1, 8), (3, ((4, 5), (6, 7))))), J, Y, 4, 2),
        (11, (2, ((4, 7), ((((1, 8), (9, 10)), 3), (5, 6)))),
         list(Z), list(Z.values()), 6, 3),
    ]:
        C, D, S, K = rows(n, T, links)
        assert len(K) == b and gcd(d, *w) == 1 and min(w) == 1
        assert rank(C) == rank(D+S+K[:-1]) == len(links)
        assert all(sum(a*x for a, x in zip(r, w)) == 2*d for r in C)
        assert all(sum(a*x for a, x in zip(r, w)) == d for r in D+S+K)
        print("Extreme", n, "sites", b, "branches, denominator", d)


if __name__ == "__main__":
    verify_rows()
    by_section()
    examples()
