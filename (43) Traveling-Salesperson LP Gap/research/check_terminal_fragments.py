"""Check the path and cycle states without optimization software."""
from fractions import Fraction as Q
from itertools import product
"""Finite enlargement checks with exact shortest paths and subset tour DP."""
from fractions import Fraction as Q
from itertools import combinations


def distances(n, edges):
    d = [[10**9 if u != v else 0 for v in range(n)] for u in range(n)]
    p = [[[] for v in range(n)] for u in range(n)]
    for i, (u, v, price) in enumerate(edges):
        if price < d[u][v]:
            d[u][v] = d[v][u] = price
            p[u][v] = p[v][u] = [i]
    for k in range(n):
        for u in range(n):
            for v in range(n):
                if d[u][v] > d[u][k]+d[k][v]:
                    d[u][v] = d[u][k]+d[k][v]
                    p[u][v] = p[u][k]+p[k][v]
    return d, p


def tour(d):
    # Paths start at city zero. Bit k represents city k+1.
    n = len(d)
    tab = [{0: 0}]
    for mask in range(1, 1 << (n-1)):
        states = {}
        rem = mask
        while rem:
            b = rem & -rem
            v = b.bit_length()
            states[v] = min(x+d[u][v] for u, x in tab[mask ^ b].items())
            rem ^= b
        tab.append(states)
    return min(x+d[u][0] for u, x in tab[-1].items())





def states(n, edges, s, t):
    best = {}
    for h in product(range(3), repeat=len(edges)):
        labels = list(range(n))
        price = bd = 0
        for copies, (u, v, a) in zip(h, edges):
            if copies:
                price += copies*a
                if copies == 1:
                    bd ^= (1 << u) | (1 << v)
                x, y = labels[u], labels[v]
                labels = [x if i == y else i for i in labels]
        if set(labels) != {labels[s], labels[t]}:
            continue
        if bd == (1 << s) | (1 << t):
            assert labels[s] == labels[t]
            tag = "P"
        elif bd == 0:
            tag = "C" if labels[s] == labels[t] else "D"
        else:
            continue
        best[tag] = min(price, best.get(tag, price))
    return best


def one(n, edges, s, t, y, r=3):
    v = states(n, edges, s, t)
    b = max(e[-1] for e in edges)
    C, P, D = [v[t] for t in "CPD"]
    assert C == tour(distances(n, edges)[0]) and C-D <= 2*b
    delta = abs(P-C)
    m = 0 if C == P else 1 if P > C else 2
    N = C+2*delta if C >= P else P+delta
    cuts = []
    for x in range(1, 1 << (n-1)):
        I = [i for i, (u, w, a) in enumerate(edges) if (x >> u ^ x >> w) & 1]
        price = sum(y[i] for i in I)
        if (x >> s ^ x >> t) & 1:
            if price < 1:
                cuts.append((I, price))
        else:
            assert price >= 2
    assert len(cuts) <= 1
    y = list(y)
    if cuts:
        I, val = cuts[0]
        y[min(I, key=lambda i: edges[i][2])] += 1-val
    F = sum(x*a for x, (_, _, a) in zip(y, edges))
    assert 3*N-4*(F+m*delta) == 2*P+C-4*F
    # For a path of total integral price r*delta use unit links.
    arms = {"P": r*delta, "C": 2*r*delta, "D": 2*r*delta-2}
    best = 10**10
    broken = False
    for inside in product("PCD", repeat=r):
        if len({x == "P" for x in inside}) > 1 or inside.count("D") > 1:
            continue
        for outside in product("PCD", repeat=m):
            if (outside.count("P")+int(inside[0] == "P")) % 2:
                continue
            if inside.count("D") and outside.count("D") == m and m:
                continue
            cost = sum(v[tag] for tag in inside)+sum(arms[tag] for tag in outside)
            if cost < best:
                best = cost
                broken = False
            if cost == best and "D" in inside:
                broken = True
    assert best >= r*N-2*b
    if m == 0 or r*(n-1+m*delta) <= 14:
        graph, amounts = [], []
        nxt = r+int(m > 0)
        for j in range(r):
            M = {s: j, t: j+1 if m else (j+1) % r}
            for i in range(n):
                if i not in M:
                    M[i] = nxt
                    nxt += 1
            graph += [(M[i], M[k], a) for i, k, a in edges]
            amounts += y
        for _ in range(m):
            a = [0]+list(range(nxt, nxt+r*delta-1))+[r]
            nxt += r*delta-1
            graph += [(i, j, 1) for i, j in zip(a, a[1:])]
            amounts += [Q(1)]*(r*delta)
        assert tour(distances(nxt, graph)[0]) == best
        assert sum(x*a for x, (_, _, a) in zip(amounts, graph)) == r*(F+m*delta)
        assert all(sum(x for x, (i, j, _) in zip(amounts, graph) if (u >> i ^ u >> j) & 1) >= 2
                   for u in range(1, 1 << (nxt-1)))
    return P, C, D, best, broken, bool(cuts)


def main():
    results = [one(2, [(0, 1, 1)], 0, 1, [Q(2, 3)]),
               one(3, [(0, 1, 1), (1, 2, 1)], 0, 2, [Q(3, 4), Q(5, 4)])]
    for n in range(3, 8):
        E = [(i, (i+1) % n, 1) for i in range(n)]
        results.append(one(n, E, 0, n//2, [Q(1)]*n))
    assert {int(a > b)-int(a < b) for a, b, *_ in results} == {-1, 0, 1}
    assert any(row[-2] for row in results) and sum(row[-1] for row in results) == 2
    print("P, C, disconnected, closed chain, broken, repaired", results)


if __name__ == "__main__":
    main()
