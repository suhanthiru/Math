"""Quadratic pair masses on a trivalent tree. All values in units of 1/(9*d*d)."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from random import Random

from check_path_completion import graph, linkset, route
from check_terminal_pivots import joined


def g(t, d):
    return max(0, 2*t-d)**2


def allocate(a, b, c, e, d):
    s = a+b+c+e
    assert s <= d
    val = g(s, d)+sum(g(x, d) for x in (a, b, c, e))
    val -= sum(g(x, d) for x in (a+b, c+e, a+c, b+e))
    r = max(0, 2*s-d)

    def cap(x, y):
        return 4*min(2*x*y, r*x, r*y)

    p, q = cap(a, e), cap(b, c)
    assert 0 <= val <= p+q
    if val == 0:
        return F(0), F(0)
    return F(val*p, p+q), F(val*q, p+q)


def hierarchies(n, adj, names, wt, X, v, u):
    """All nonempty clusters looking from v towards u, restricted to X."""
    out = {X}
    if u < n:
        return out
    edge = names[tuple(sorted((v, u)))]
    # Choose once on the entire edge. Every angle uses the restriction.
    W = sorted((w for w in adj[u] if w != v),
               key=lambda w: -wt(edge & names[tuple(sorted((u, w)))]))
    Y = X
    for w in W:
        Z = X & names[tuple(sorted((u, w)))]
        if Z:
            out.update(hierarchies(n, adj, names, wt, Z, u, w))
            Y = Y-Z
            if Y:
                out.add(Y)
    assert not Y
    return out


def child_sets(clusters, X):
    inside = {A & X for A in clusters if A & X and A & X != X}
    return [A for A in inside if not any(A < B for B in inside)]


def law_in_angle(X, L, R, w, d, wt, pairs):
    fam = {A & B for A, B in product(L, R) if A & B}
    local = {}
    for H in sorted(fam, key=len):
        if len(H) == 1:
            i, = H
            local[i, i] = F(g(w[i], d))
        else:
            splits = [s for s in (child_sets(L, H), child_sets(R, H)) if s]
            (I, J), (K, M) = splits[0], splits[-1]
            assert I | J == H and K | M == H and not I & J and not K & M
            A, B, C, E = I & K, I & M, J & K, J & M
            p, q = allocate(wt(A), wt(B), wt(C), wt(E), d)
            for Y, Z, mass in [(A, E, p), (B, C, q)]:
                for i, j in product(Y, Z):
                    e = min(i, j), max(i, j)
                    r = mass*w[i]*w[j]/(wt(Y)*wt(Z))
                    assert e not in local and 0 <= r <= 8*w[i]*w[j]
                    local[e] = r
        total = Counter()
        for i, j in combinations_with_replacement(sorted(H), 2):
            total[i] += local[i, j]
            total[j] += local[i, j]
        assert sum(total.values()) == 2*g(wt(H), d)
        for i in H:
            assert total[i] <= 4*w[i]*max(0, 2*wt(H)-d)
    for e, r in local.items():
        assert pairs.setdefault(e, r) == r
    return len(fam)


def disjoint_pairs(parts, X, rem):
    """Normalize to a fractional matching of size two and decompose."""
    T = sum(rem.values())/2
    rows = [(u, sum(rem[i] for i in u)) for P in parts for u in P]
    assert all(0 <= t <= T for u, t in rows) and min(rem.values()) >= 0
    allowed = [(i, j) for i, j in combinations(sorted(X), 2)
               if all(i not in u or j not in u for u, t in rows)]
    extra = dict.fromkeys(allowed, F(0))
    while T:
        rows = [(u, sum(rem[i] for i in u)) for P in parts for u in P]
        for i, j in allowed:
            if not rem[i] or not rem[j]:
                continue
            steps = [T-t for u, t in rows if i not in u and j not in u]
            r = min(rem[i], rem[j], *steps) if steps else min(rem[i], rem[j])
            if r > 0:
                break
        else:
            raise AssertionError("no positive step")
        extra[i, j] += r
        T -= r
        rem[i] -= r
        rem[j] -= r
    assert not any(rem.values())
    return extra
def make_law(n, adj, weights, d, obstruction=False):
    links = sorted(weights)
    w = [weights[e] for e in links]
    assert all(0 < t <= d for t in w)
    paths = [linkset(route(adj, *e)) for e in links]
    names = {e: frozenset(i for i, p in enumerate(paths) if e in p)
             for e in set.union(*paths)}

    def wt(A):
        return sum(w[i] for i in A)

    assert len(names) == len(adj)-1 and all(wt(A) == 2*d for A in names.values())
    pairs, angles = {}, defaultdict(set)
    cnt, largest = 0, 0
    for v in adj:
        if v < n:
            continue
        for a, b in combinations(adj[v], 2):
            X = names[tuple(sorted((v, a)))] & names[tuple(sorted((v, b)))]
            if not X:
                continue
            assert wt(X) <= d
            L, R = (hierarchies(n, adj, names, wt, X, v, u) for u in (a, b))
            cnt += law_in_angle(X, L, R, w, d, wt, pairs)
            largest = max(largest, len(X))
            angles[v].add(X)

    def value(i, j):
        return pairs[min(i, j), max(i, j)]

    def incidence(A, i):
        return value(i, i)+sum(value(i, j) for j in A)

    def total(A):
        return sum(value(i, j) for i, j in combinations_with_replacement(A, 2))

    for f, X in names.items():
        parts = []
        for v in f:
            if v >= n:
                P = [A for A in angles[v] if A <= X]
                assert sum(map(len, P)) == len(X) and set.union(set(), *P) == X
                parts.append(P)
        for p in parts:
            for A in p:
                assert total(A) == g(wt(A), d)
        rem = {}
        for i in X:
            common = set().union(*(A for p in parts for A in p if i in A))
            rem[i] = 8*w[i]*d-incidence(common, i)
            assert rem[i] >= 0
        extra = disjoint_pairs(parts, X, rem)
        assert not pairs.keys() & extra.keys()
        pairs.update(extra)
        assert total(X) == 8*d*d
        assert all(incidence(X, i) == 8*w[i]*d for i in X)

    worst = F(0)
    if obstruction:
        for v in angles:
            assert len(angles[v]) == 3
            for P, Q in combinations(angles[v], 2):
                R, = angles[v]-{P, Q}
                for i, j in product(P, Q):
                    upper = sum(min(value(i, k), value(j, k)) for k in R)
                    worst = max(worst, value(i, j)-upper)
    return cnt, largest, worst/(d*d)


def collapse(n, adj, weights, d, rng):
    L = [(v, u) for v in adj for u in adj[v] if n <= v < u]
    rng.shuffle(L)
    for v, u in L:
        if v in adj and u in adj and rng.randrange(4):
            adj[v].remove(u)
            for t in adj.pop(u):
                if t != v:
                    adj[t].remove(u)
                    adj[t].append(v)
                    adj[v].append(t)
    return n, adj, weights, d

def random_input(n, d, rng):
    pieces = list(range(1, n))
    while len(pieces) > 1:
        a = pieces.pop(rng.randrange(len(pieces)))
        b = pieces.pop(rng.randrange(len(pieces)))
        pieces.append((a, b))
    T, = pieces
    w = Counter()

    def split(P):
        if isinstance(P, int):
            return [P]*(2*d)
        x, y = map(split, P)
        rng.shuffle(x)
        rng.shuffle(y)
        for i, j in zip(x[d:], y[d:]):
            w[min(i, j), max(i, j)] += 1
        return x[:d]+y[:d]

    for j in split(T):
        w[0, j] += 1
    return n, graph(n, T), w, d


def run():
    D = 36
    cnt = 0
    for a in range(D+1):
        for b in range(D+1-a):
            for c in range(D+1-a-b):
                for e in range(D+1-a-b-c):
                    allocate(a, b, c, e, D)
                    cnt += 1
    rng = Random(4412)
    results = [make_law(*random_input(n, d, rng)) for n in (6, 12, 18, 25)
               for d in (2, 3, 5, 6, 10, 13, 23)]
    additional = [collapse(*random_input(n, d, rng), rng) for n in (9, 16, 27, 40)
                  for d in (2, 4, 8, 11, 17, 29)]
    print("Max degree", max(len(L) for n, adj, w, d in additional for L in adj.values()))
    results.extend(make_law(*case) for case in additional)
    G = joined()
    n, adj, links, rank = G.finish()
    w = {links[e]: int(3*t) for e, t in G.x.items()}
    assert len(w) == rank == 26
    _, _, gap = make_law(n, adj, w, 3, True)
    assert gap > 0
    print("Quadratic pairs", cnt, "local capacity tests", len(results),
          "trees", sum(k for k, _, _ in results), "bundles",
          "max size", max(s for _, s, _ in results), "gap in ninths", gap)


if __name__ == "__main__":
    run()
