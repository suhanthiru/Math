"""Exact checks for cyclic-charges.md, using only the Python standard library."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import deque


def edge(u, v):
    assert u != v
    return tuple(sorted((u, v)))


def partitions(labels, n):
    if len(labels) == n:
        yield labels
        return
    for i in range(max(labels) + 2):
        yield from partitions(labels + (i,), n)


def components(vertices, edges):
    labels = {v: v for v in vertices}
    for u, v in edges:
        a, b = labels[u], labels[v]
        if a != b:
            for z in labels:
                if labels[z] == a:
                    labels[z] = b
    return len(set(labels.values()))


def pointwise(n, E, mandatory=()):
    """All connected partitions, including the all-inactive and one-cycle cases.

    Weight each edge by a small integer, then normalize by the minimum cyclic
    cut weight. Graphs admitting no cyclic cut allow arbitrary normalization.
    """
    V = frozenset(range(n))
    E = sorted(E)
    w = {e: 1 + i % 3 for i, e in enumerate(E)}
    cyclic = {}
    connected = {}
    boundary = {}
    for raw in product((0, 1), repeat=n):
        S = frozenset(i for i, x in enumerate(raw) if x)
        inside = [e for e in E if set(e) <= S]
        c = components(S, inside)
        cyclic[S] = len(inside) + c > len(S)
        connected[S] = c == 1
        boundary[S] = {e for e in E if len(set(e) & S) == 1}
    scale = min((sum(w[e] for e in boundary[S]) for S in cyclic
                 if cyclic[S] and cyclic[V - S]), default=17)
    assert scale > 0
    rows = []
    for bits in product((0, 1), repeat=len(E)):
        O = {e for e, bit in zip(E, bits) if bit}
        if all(sum(v in e for e in O) % 2 == 0 for v in V):
            rows.append((O, {v for e in O for v in e}))
    count = 0
    for labels in partitions((0,), n):
        if any(labels[u] != labels[v] for u, v in mandatory):
            continue
        parts = [frozenset(v for v in V if labels[v] == i)
                 for i in range(max(labels) + 1)]
        if not all(connected[S] for S in parts):
            continue
        for O, active in rows:
            charge = 0
            for S in parts:
                F = boundary[S]
                charge += sum(w[e] for e in F - O)
                if not cyclic[S] and S.isdisjoint(active):
                    charge += max(0, scale - sum(w[e] for e in F))
            k = components(set(labels), [(labels[u], labels[v])
                                         for u, v in O.union(mandatory)])
            assert charge >= scale * (k - 1)
            count += 1
    return count


def phi(z):
    return min(z, (1 + z) / 3)


def limits(g):
    lo = Q(g + 8, 3 * g + 4) if g <= 12 else Q(12, g + 12)
    return lo, 1 - Q(8, 3 * g + 4)


def local_tests():
    count = 0
    for g in range(10, 51):
        lo, hi = limits(g)

        def slack(z):
            return (4 * z / 3 - phi(z)) / 4 - (1 - phi(z)) / g

        assert slack(lo) == 0 and slack(hi) == Q(1, 6) - Q(1, g)
        assert Q(2, g) < lo < Q(2, 3) < hi
        assert lo > Q(16, 3 * g + 4) and 1 - hi / 2 > lo
        grid = sorted(z for z in {lo, hi, *(Q(i, 48) for i in range(49))}
                      if lo <= z <= hi)
        for a, b in product(grid, repeat=2):
            c = 2 - a - b
            if not (a <= b <= c and lo <= c <= hi):
                continue
            triple = (a, b, c)
            D = [slack(z) for z in triple]
            q = 1 - sum(phi(z) for z in triple) / 2
            assert min(D) >= 0 and q >= 0
            assert sum(D) >= q * (1 - Q(3, g))
            assert all(sum(D) - d >= q * (Q(1, 2) - Q(2, g)) for d in D)
            count += 1
    return count


def matching_classes(n, classes):
    for M in classes:
        assert len(M) == n // 2 and {v for e in M for v in e} == set(range(n))
    assert len(set.union(*classes)) == len(classes) * (n // 2)


def law_test(n, x, labels, rows):
    """Check the actual row edges, means and contracted component counts."""
    assert all(m >= 0 for m, O in rows) and sum(m for m, O in rows) == 1
    degree = [0] * n
    for e, z in x.items():
        assert sum(m for m, O in rows if e in O) == phi(z)
        for v in e:
            degree[v] += z
    assert all(a == 2 for a in degree)
    need = 0
    for m, O in rows:
        assert O <= x.keys()
        odd = set()
        for e in O:
            odd.symmetric_difference_update(e)
        assert not odd
        k = components(set(labels), [(labels[u], labels[v]) for u, v in O])
        need += m * (k - 1)
    budget = sum((4 * z / 3 - phi(z)) / 2 for (u, v), z in x.items()
                 if labels[u] != labels[v])
    assert need > budget
    return need, budget


def girth(n, E):
    adj = [set() for _ in range(n)]
    for u, v in E:
        adj[u].add(v)
        adj[v].add(u)
    best = n + 1
    for s in range(n):
        dist = {s: 0}
        parent = {s: -1}
        queue = deque([s])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v] = 1 + dist[u]
                    parent[v] = u
                    queue.append(v)
                elif v != parent[u]:
                    best = min(best, dist[v] + dist[u] + 1)
    return best


def lower_example(g):
    """Complete bipartite host for checking the law. Only g=10 uses its girth."""
    m = 2 * g
    n = m * g
    exterior = {edge(i * g + j, (g + j) * g + i)
                for i, j in product(range(g), repeat=2)}
    alternating = [set(), set()]
    for ring in range(m):
        step = 3 if g == 10 and ring % 2 else 1
        cycle = [ring * g + (j * step) % g for j in range(g)]
        for j in range(g):
            alternating[j % 2].add(edge(cycle[j], cycle[j - 1]))
    matching_classes(n, [exterior] + alternating)
    lo, hi = limits(g)
    a = (lo + max(2 * (1 - hi), Q(2, g))) / 2
    assert Q(2, g) < a < lo < 1 - a / 2 <= hi
    rings = set.union(*alternating)
    x = {e: a if e in exterior else 1 - a / 2 for e in exterior | rings}
    p, t = phi(a), phi(1 - a / 2)
    rows = [(p / 2, exterior | M) for M in alternating]
    rows += [(t - p / 2, rings), (1 - t - p / 2, set())]
    pair = law_test(n, x, [i // g for i in range(n)], rows)
    assert pair == ((1 - p) * (m - 1), m * g * (4 * a / 3 - p) / 4)
    if g == 10:
        assert girth(n, x) == g and n == 200 and a == Q(1, 2)
        assert pair == (Q(19, 2), Q(25, 3))
        # Every split of the host by pure and mixed rings.
        for yl, yr in product(range(5), repeat=2):
            y = yl + yr
            if y > 4:
                continue
            l, r = g - yl, g - yr
            for al, ar in product(range(l + 1), range(r + 1)):
                if 0 < al + ar < l + r:
                    assert al * (r - ar) + ar * (l - al) + 2 * y >= g
                else:
                    # A cyclic shore in only mixed rings projects to a
                    # closed trail, using at least four host vertices.
                    if y >= 4:
                        assert 2 * y + g - 2 * yl * yr >= g
        return pair


def upper_example(g):
    """Check the law and counting formula on a K_{d,d} host."""
    d = g // 2
    m = d * d
    n = 2 * m
    M = {edge(2 * i, 2 * i + 1) for i in range(m)}
    R = set()
    B = set()
    for i, j in product(range(d), repeat=2):
        start = 2 * (i * d + j) + 1
        R.add(edge(start, 2 * (i * d + (j + 1) % d)))
        B.add(edge(start, 2 * (((i + 1) % d) * d + j)))
    matching_classes(n, [M, R, B])
    lo, hi = limits(g)
    for eps in (Q(0), (1 - hi + max(0, 2 * lo - 1)) / 2):
        assert 1 - eps > hi
        if eps:
            assert lo < (1 + eps) / 2 < hi
        x = {e: 1 - eps if e in M else (1 + eps) / 2 for e in M | R | B}
        rows = [(Q(1, 6), set()), ((1 + 2 * eps) / 6, R | B),
                ((2 - eps) / 6, M | R), ((2 - eps) / 6, M | B)]
        pair = law_test(n, x, [i // 2 for i in range(n)], rows)
        assert pair == (Q(m - 1, 6) + (2 - eps) / 3 * (Q(m, d) - 1),
                        m * (1 + 3 * eps) / 6)


if __name__ == "__main__":
    assert __debug__, "Run without -O"
    prism = {(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5),
             (0, 3), (1, 4), (2, 5)}
    print("Pointwise partition and even-set cases",
          pointwise(4, combinations(range(4), 2))
          + pointwise(6, product(range(3), range(3, 6)))
          + pointwise(6, prism)
          + pointwise(6, prism | {(0, 4), (2, 3)}, {(0, 3)}))
    print("Rational cubic vertex tests", local_tests())
    for g in range(10, 25, 2):
        pair = lower_example(g)
        if pair:
            print("200-vertex example, need and budget", *pair)
        upper_example(g)
    print("Both construction formulas checked for even g from 10 to 24")
