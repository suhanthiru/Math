"""Local improvements for the constructive proof.

The input graph has degree one on the new leaves and degree three
elsewhere. Edges are increasing pairs. A routine that finds a strict
improvement restarts the outer loop by raising Better.
"""
from itertools import product

X, Y, Z, HOLE = range(4)
COLORS = frozenset((X, Y, Z))


def edge(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def graph(vertices, es):
    adj = {p: [] for p in vertices}
    for x, y in es:
        adj[x].append(y)
        adj[y].append(x)
    return {p: tuple(sorted(qs)) for p, qs in adj.items()}


def proper(g, f):
    for p in g:
        seen = [f[edge(p, q)] for q in g[p] if f[edge(p, q)] != HOLE]
        if len(seen) != len(set(seen)) or not set(seen) <= COLORS:
            return False
    return True


def greedy(g, f):
    """Fill easy holes in place. Existing colors are preserved."""
    free = {p: COLORS.difference(f[edge(p, q)] for q in g[p]) for p in g}
    for (p, q), a in f.items():
        if a == HOLE and (common := free[p] & free[q]):
            b = min(common)
            f[p, q] = b
            free[p] = free[p] - {b}
            free[q] = free[q] - {b}


def swap(f, start, a, b):
    """Interchange two colors on the component containing start."""
    adj = {}
    for (u, v), t in f.items():
        if t in (a, b):
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)
    seen, todo = {start}, [start]
    while todo:
        u = todo.pop()
        for v in adj.get(u, []):
            if v not in seen:
                seen.add(v)
                todo.append(v)
    for (u, v), t in f.items():
        if u in seen and t in (a, b):
            f[u, v] = a + b - t
    return seen


class Better(Exception):
    """A proper coloring of strictly better potential, checked at restart."""

    def __init__(self, f, reason):
        super().__init__(reason)
        self.f, self.reason = f, reason


def potential(g, f):
    # A regular state scores the sum of its type ranks. The formula
    # also works for irregular states, where the sum lies in [0,3n].
    n = nx = ny = 0
    for (p, q), a in f.items():
        if a == HOLE:
            n += 1
            both = {f[edge(p, x)] for x in g[p]} & {f[edge(q, x)] for x in g[q]}
            nx += X in both
            ny += Y in both
    return n, -(2*nx+ny)


def fill_incident(g, f, u, why):
    """Two defects at u. Fill one, using one path interchange if needed."""
    ns = [v for v in g[u] if f[edge(u, v)] == HOLE]
    assert len(ns) >= 2
    free = COLORS.difference(f[edge(u, x)] for x in g[u])
    for v in ns:
        if avail := free.difference(f[edge(v, x)] for x in g[v]):
            f[edge(u, v)] = min(avail)
            raise Better(f, why)
    a, = COLORS - free
    used = swap(f, u, a, min(free))
    v = next(v for v in ns if v not in used)
    f[edge(u, v)] = a
    raise Better(f, why)


def slide(f, path, x):
    """Move the deficit to its first contact x along this alternating path."""
    hole = edge(path[0], path[-1])
    assert f[hole] == HOLE
    for p, q in zip(path, path[1:]):
        e = edge(p, q)
        f[hole], f[e] = f[e], HOLE
        if q == x:
            return
        hole = e
    raise AssertionError("contact is missing")


class Family:
    """Extract disjoint alternating cycles, or find a smaller coloring."""

    def __init__(self, g, leaves, f):
        assert proper(g, f)
        self.g, self.f, self.leaves = g, f, leaves
        self.cycle, self.hue = [], []
        self.owner, self.spoke, self.next, self.prev = {}, {}, {}, {}
        inc = {p: {f[edge(p, q)]: q for q in g[p]} for p in g}
        for p in g:
            if len(inc[p]) < len(g[p]):
                fill_incident(g, f.copy(), p, 'adjacent defects')
        for u, v in ((x,y) for x in g for y in g[x] if x < y and f[x,y] == HOLE):
            common = COLORS - inc[u].keys() - inc[v].keys()
            if common:
                raise Better({**f, (u, v): min(common)}, 'free color')
            a, = COLORS & inc[u].keys() & inc[v].keys()
            b, = COLORS - inc[u].keys()
            c = 3 - a - b
            path = [u]
            t = c
            while t in inc[path[-1]]:
                path.append(inc[path[-1]][t])
                t = 3 - a - t
            if path[-1] != v:
                ff = f.copy()
                swap(ff, u, b, c)
                ff[u, v] = c
                raise Better(ff, 'separate alternating paths')
            assert len(path) % 2 == 1 and len(path) >= 3
            for p in path[1:-1]:
                if HOLE in inc[p]:
                    ff = f.copy()
                    slide(ff, path, p)
                    fill_incident(g, ff, p, 'foreign defect')
            i = len(self.cycle)
            for p in path:
                if p in self.owner:
                    # The other cycle contains a defect endpoint here only
                    # if we already found a foreign defect. Both contacts
                    # are therefore internal to their alternating paths.
                    ff = f.copy()
                    slide(ff, path, p)
                    slide(ff, self.cycle[self.owner[p]], p)
                    fill_incident(g, ff, p, 'intersecting cycles')
            self.cycle.append(path)
            self.hue.append(a)
            for p, q in zip(path, path[1:]+path[:1]):
                self.owner[p] = i
                self.spoke[p] = inc[p][a]
                self.next[p], self.prev[q] = q, p
        self.link, self.mark, self.shared = {}, set(), {}
        for p, z in self.spoke.items():
            if z in leaves:
                self.mark.add(p)
            elif z in self.owner:
                if self.owner[z] != self.owner[p]:
                    self.link[p] = self.owner[z]
            else:
                partners = tuple(r for r in g[z] if r != p and r in self.owner)
                if partners:
                    self.shared[p] = partners

    def color(self, p):
        return self.hue[self.owner[p]]

    def adj(self, p, q):
        return self.next[p] == q or self.prev[p] == q

    def prepare(self, ff, p, q, b):
        """Make pq the defect with b missing at p."""
        assert self.adj(p, q) and b != self.color(p)
        ff[edge(p, q)] = HOLE
        step = self.next if self.next[p] == q else self.prev
        a = self.color(p)
        while q != p:
            r = step[q]
            ff[edge(q, r)] = b
            b = 3 - a - b
            q = r

    def offers(self, p):
        # An offer is the new spoke color and a supporting position,
        # or None for a mark.
        if p in self.mark or p in self.link:
            for b in sorted(COLORS - {self.color(p)}):
                yield b, (self.spoke[p] if p in self.link else None)
        for t in self.shared.get(p, ()):
            yield self.color(t), t

    def accept(self, ff, p, b, t):
        z = self.spoke[p]
        if t is not None:
            self.prepare(ff, t, self.next[t], b if t == z else self.color(p))
            if t != z:
                ff[edge(t, z)] = self.color(p)
        ff[edge(p, z)] = b

    def turn(self, p, q, b, t):
        ff = self.f.copy()
        self.prepare(ff, p, q, b)
        self.accept(ff, p, b, t)
        return Family(self.g, self.leaves, ff)

    def adjacent_rules(self):
        for p, q in self.next.items():
            a = self.color(p)
            u, v = self.spoke[p], self.spoke[q]
            if p in self.link and q in self.link and self.adj(u, v):
                b, c = sorted(COLORS - {a})
                ff = self.f.copy()
                self.prepare(ff, p, q, b)
                self.prepare(ff, u, v, b)
                ff[edge(p, u)], ff[edge(q, v)] = b, c
                ff[edge(p, q)] = ff[edge(u, v)] = a
                raise Better(ff, 'linked square')
            for (b, t), (c, w) in product(self.offers(p), self.offers(q)):
                if b == c or (t is not None and w is not None and self.owner[t] == self.owner[w]):
                    continue
                ff = self.f.copy()
                self.prepare(ff, p, q, b)
                self.accept(ff, p, b, t)
                self.accept(ff, q, c, w)
                ff[edge(p, q)] = a
                raise Better(ff, 'incompatible offers')

    def spacing(self):
        self.adjacent_rules()
        for p, q in self.next.items():
            r = self.next[q]
            if (p not in self.mark and p not in self.link) or (r not in self.mark and r not in self.link):
                continue
            if p in self.link and self.link[p] == self.link.get(r):
                continue
            a = self.color(p)
            b, t = next(self.offers(p))
            new = self.turn(p, q, b, t)
            new.adjacent_rules()
            # A link at r would have made the adjacency test fail.
            assert r in self.mark and new.spoke[q] == r
            ff = new.f.copy()
            c = 3 - a - b
            new.prepare(ff, p, q, c)
            new.accept(ff, p, c, t)
            ff[edge(q, r)], ff[edge(r, self.spoke[r])] = a, b
            ff[edge(p, q)] = b
            raise Better(ff, 'two-step mark')

    def ranking(self, stats, *, keep_marks=False):
        for p, q in self.next.items():
            a = self.color(p)
            if a != X and (p in self.link or (p in self.mark and not keep_marks)):
                t = self.spoke[p] if p in self.link else None
                new = self.turn(p, q, X, t)
                raise Better(new.f, 'promote link' if t is not None else 'promote mark')
            for u, v in product(self.shared.get(p, ()), self.shared.get(q, ())):
                b = self.color(u)
                assert b == self.color(v)
                if b <= a or self.owner[u] == self.owner[v]:
                    continue
                # Lower colors have larger numeric indices. Promote
                # both through a five-edge alternating path.
                stats['five-edge attempt'] += 1
                ff = self.f.copy()
                s = self.next[q]
                r = self.next[s]
                self.prepare(ff, s, r, b)
                if ff[edge(p, q)] != b:
                    self.prepare(ff, s, r, 3 - a - b)
                for x in (u, v):
                    self.prepare(ff, x, self.next[x], a)
                z, w = self.spoke[p], self.spoke[q]
                path = (u, z, p, q, w, v)
                for x, y in zip(path, path[1:]):
                    e = edge(x, y)
                    ff[e] = a + b - ff[e]
                new = Family(self.g, self.leaves, ff)
                raise Better(new.f, 'five-edge promotion')

    def transfer(self, stats):
        for u, v in self.next.items():
            if self.color(u) == X:
                continue
            for d, c in product(self.shared.get(u, ()), self.shared.get(v, ())):
                if self.color(c) != X or self.owner[d] == self.owner[c]:
                    continue
                for x, y, p, q in ((d, c, u, v), (c, d, v, u)):
                    for step in (self.next, self.prev):
                        r = step[step[x]]
                        if r in self.mark or (r in self.link and self.link[r] != self.owner[y]):
                            stats['transfer attempt'] += 1
                            new = self.turn(q, p, X, y)
                            new.spacing()
                            raise AssertionError("transfer must expose a spacing violation")


def stabilize(g, leaves, f, stats):
    """Get a regular family satisfying all selection rules in polynomial time."""
    while True:
        greedy(g, f)
        try:
            a = Family(g, leaves, f)
            assert all(len(c) >= 5 for c in a.cycle)
            a.spacing()
            a.ranking(stats)
            a.transfer(stats)
            return a
        except Better as change:
            assert proper(g, change.f)
            assert potential(g, change.f) < potential(g, f)
            stats[change.reason] += 1
            f = change.f
