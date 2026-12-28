"""Terminal pivot tests, including the ten-city central obstruction."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd

from check_path_completion import route, linkset, rank
from check_third_assembly import partial, finish
from check_joint_omissions import comp

HALF = F(1, 2)
THIRD = F(1, 3)


class Arms:
    def __init__(self, A, B, C):
        # Nodes are strings. The first three arms have temporary leaf ends.
        self.adj = defaultdict(list)
        self.x, self.end = {}, {}
        for arm in ['AB', 'BC', 'AC']:
            self.tree_edge('o', arm)
        self.names('AB', 'AC', A)
        self.names('AB', 'BC', B)
        self.names('AC', 'BC', C)
        self.checks = []

    def tree_edge(self, u, v):
        self.adj[u].append(v)
        self.adj[v].append(u)

    def names(self, u, v, group):
        assert sum(group.values()) == 1 and min(group.values()) > 0
        for e, t in group.items():
            assert e not in self.x
            self.x[e] = t
            self.end[e] = {u, v}

    def split(self, arm, left, i, j, fresh=None, interior=False):
        left = set(left)
        right = {e for e, ends in self.end.items() if arm in ends}-left
        t = self.x[i]
        assert i in left and j in right and t == self.x[j] <= HALF
        assert sum(self.x[e] for e in left) == sum(self.x[e] for e in right) == 1
        self.checks.append((arm, left, right, i, j, interior))
        a, b = arm+'0', arm+'1'
        for child, group in [(a, left-{i} | {j}), (b, right-{j} | {i})]:
            self.tree_edge(arm, child)
            for e in group:
                self.end[e].remove(arm)
                self.end[e].add(child)
        self.names(a, b, fresh or {arm+'u': F(1)})

    def finish(self):
        leaves = [v for v in self.adj if len(self.adj[v]) == 1]
        inner = [v for v in self.adj if len(self.adj[v]) != 1]
        n = len(leaves)
        assert len(inner) == n-2 and all(len(self.adj[v]) == 3 for v in inner)
        assert all(len(ends) == 2 and ends <= set(leaves) for ends in self.end.values())
        assert len({frozenset(s) for s in self.end.values()}) == len(self.end)
        idx = {v: j for j, v in enumerate(leaves+inner)}
        adj = {idx[v]: [idx[u] for u in self.adj[v]] for v in self.adj}
        links = {e: tuple(sorted(idx[u] for u in E)) for e, E in self.end.items()}
        groups = defaultdict(set)
        for e, L in links.items():
            for f in linkset(route(adj, *L)):
                groups[f].add(e)
        assert len(groups) == 2*n-3
        assert all(sum(self.x[e] for e in G) == 2 for G in groups.values())

        def group(x, y):
            return groups[tuple(sorted((idx[x], idx[y])))]

        for v in inner:
            for i, j in combinations(self.adj[v], 2):
                G = group(v, i) & group(v, j)
                assert len(G) <= 3 and sum(self.x[e] for e in G) == 1
        for v, A, B, i, j, interior in self.checks:
            p = self.adj[v][0]
            side = group(p, v)
            assert side == A | B
            assert {frozenset(group(p, k) & side) for k in self.adj[p] if k != v} == {
                frozenset(A), frozenset(B)}
            next0 = {'AC0': 'SAB', 'SAB': 'AC0'}.get(v, v+'0') if 'So' in self.adj else v+'0'
            assert group(v, next0) & side == (A-{i} | {j})
            assert group(v, v+'1') & side == (B-{j} | {i})
            assert bool(set(self.adj[p]+self.adj[v]) & set(leaves)) != interior
        W = [[int(e in G) for e in self.x] for G in groups.values()]
        return n, adj, links, rank(W)


def single(t):
    w = 1-2*t
    A = {'x': t, 'a': t, **({'r': w} if w else {})}
    G = Arms(A, {'y': t, 'b': 1-t}, {'z': t, 'c': 1-t})
    G.split('AB', A, 'x', 'y')
    G.split('BC', ['y', 'b'], 'y', 'z')
    G.split('AC', A, 'a', 'z', {'j': w, 'k': 1-w} if w else None)
    if w:
        G.split('AC0', ['x', 'r', 'z'], 'r', 'j')
    return G


def mirror(t):
    s = HALF-t
    A = {'x': t, 'a': HALF, 'r': s}
    B = {'y': t, 'b': HALF, 'l': s}
    G = Arms(A, B, {'c': HALF, 'd': HALF})
    G.split('AB', A, 'x', 'y')
    G.split('AC', A, 'a', 'c', {'i': s, 'j': 1-s})
    G.split('BC', B, 'b', 'd', {'k': s, 'h': 1-s})
    G.split('AC0', ['x', 'c', 'r'], 'r', 'i')
    G.split('BC0', ['y', 'd', 'l'], 'l', 'k')
    return G


def center():
    t = THIRD
    A = dict.fromkeys(['x', 'a1', 'a2'], t)
    B = dict.fromkeys(['y', 'b1', 'b2'], t)
    G = Arms(A, B, {'z': t, 'c': 1-t})
    G.split('AB', A, 'x', 'y', {'w': t, 'd': 1-t}, True)
    G.split('AC', A, 'a1', 'z', {'i': t, 'j': 1-t})
    G.split('AC0', ['x', 'a2', 'z'], 'x', 'i')
    G.split('BC', B, 'b1', 'z')
    G.split('AB0', ['y', 'a1', 'a2'], 'a1', 'w', {'k': t, 'l': 1-t})
    G.split('AB00', ['y', 'a2', 'w'], 'y', 'k')
    G.split('AB1', ['x', 'b1', 'b2'], 'b2', 'w')
    return G


def actual(G):
    n, adj, links, r = G.finish()
    assert n in (10, 15)
    if n == 15:
        assert r == len(links) == 26
    labels = [e for e, t in G.x.items() for _ in range(int(t*3))]
    stats = Counter()
    copies = [links[e] for e in labels]
    law, paths = partial(n, adj, copies, stats)
    gr, walks = finish(n, adj, copies, law, paths, n)
    assert len(walks) == 648
    total = Counter()
    for row in walks:
        deg = Counter()
        total.update(row)
        for (u, v), k in row.items():
            deg[u] += k
            deg[v] += k
        assert len(deg) == n and all(k % 2 == 0 for k in deg.values())
        assert all(len(set(comp(n, row.keys()-{copies[j] for j in H}))) == 1 for H in gr[:3])
    assert total == {links[e]: int(864*t) for e, t in G.x.items()}
    masses = []
    for v, A, B, i, j, inside in G.checks:
        for H, pivot in [(A, i), (B, j)]:
            k = sum(sum(labels[index] in H-{pivot} for index in row) == 2 for row in law)
            masses.append((v, pivot, F(9*k, len(law))))
            assert masses[-1][-1] == (THIRD if inside else F(1, 6))
    return n, len(links), r, len(masses)


def joined():
    A, B = center(), single(THIRD)
    # Identify the exposed ends at AC00 in A with AB0 in B.
    a, b = 'AC00', 'AB0'
    matches = {'a2': 'r', 'z': 'y', 'i': 'a', 'AC0u': 'ABu'}
    assert {e for e in A.x if a in A.end[e]} == set(matches)
    assert {e for e in B.x if b in B.end[e]} == set(matches.values())
    back = {j: i for i, j in matches.items()}
    labels = {e: back.get(e, 'S'+e) for e in B.x}
    U = A.adj[a][0]
    V = B.adj[b][0]
    A.adj.pop(a)
    A.adj[U].remove(a)
    for v, L in B.adj.items():
        if v != b:
            A.adj['S'+v] = ['S'+u for u in L if u != b]
    A.tree_edge(U, 'S'+V)
    for e in B.x:
        f = labels[e]
        ends = {'S'+v for v in B.end[e] if v != b}
        if e in back:
            assert A.x[f] == B.x[e]
            A.end[f].remove(a)
            A.end[f].update(ends)
        else:
            A.x[f] = B.x[e]
            A.end[f] = ends
    for v, X, Y, i, j, inside in B.checks:
        A.checks.append(('S'+v, {labels[e] for e in X}, {labels[e] for e in Y},
                         labels[i], labels[j], inside))
    return A


def envelope(u):
    # Cycle detection in the binary expansion, evaluated as a geometric series.
    if u in (0, 1):
        return F(u)
    seen = {}
    a, b = F(0), F(1)
    while u not in seen:
        seen[u] = a, b
        b /= 3
        if u >= HALF:
            a += 2*u*b
            u = 2*u-1
        else:
            u *= 2
    c, d = seen[u]
    return (a-b*c/d)/(1-b/d)


def run():
    N = 0
    for d in range(2, 31):
        for i in range(1, d):
            if gcd(i, d) != 1:
                continue
            u = F(i, d)
            assert envelope(u)-envelope(1-u) == 2*u-1
            if u <= HALF:
                assert 3*envelope(u) == envelope(2*u)
            t = u/2
            assert mirror(t).finish()[0] == 8
            if t >= F(1, 4):
                assert single(t).finish()[0] == 7
            N += 1
    assert single(HALF).finish()[0] == 6
    print("Terminal arms", N, "central (leaves, links, rank, mass checks)", actual(center()), actual(joined()))


if __name__ == "__main__":
    run()
