"""Triangle and dense-pair reductions with a reversible contraction record."""
from functools import cache
from itertools import combinations
import json
from pathlib import Path

from audit_local import P, T, expand, skeleton
from choose import arcs, neighborhood
from rotate import COLORS, HOLE, X, edge, graph, swap


@cache
def table():
    data = json.loads((Path(__file__).resolve().parents[1]/'proofs'/'local.json').read_text())
    rows = {}
    for r in data['pairs']:
        chords = tuple(tuple(e) for e in r['chords'])
        key = (r['n'], r['m'], r['word'])
        rows.setdefault(key, {})[chords] = r
    return rows, data['expand']


def exception(g):
    """Check only the constant orders 10 and 12. Map host vertices to the model."""
    if len(g) not in (10, 12) or any(len(row) != 3 for row in g.values()):
        return None
    model = P if len(g) == 10 else T
    h = graph(range(len(g)), model)

    def extend(p):
        if len(p) == len(g):
            return p
        u = max((x for x in g if x not in p), key=lambda x: sum(y in p for y in g[x]))
        for i in h:
            if i not in p.values() and all((x in g[u]) == (p[x] in h[i]) for x in p):
                t = extend({**p, u: i})
                if t is not None:
                    return t
        return None

    return extend({})


def triangle(g):
    for x in g:
        for y, z in combinations(g[x], 2):
            if min(y, z) < x or z not in g[y]:
                continue
            group = (x, y, z)
            out = [(u, v) for u in group for v in g[u] if v not in group]
            if len({v for u, v in out}) == len(out):
                return group, out
    return None


class Frame:
    """Replace group by its first vertex. A patch signals a two-port row."""

    def __init__(self, group, out, patch=None):
        self.group, self.out, self.patch = group, out, patch
        self.t = group[0]
        self.zone = set(group)

    def project(self, g, f):
        self.bound = sum(c == HOLE for c in f.values())
        ff = {e: c for e, c in f.items() if not self.zone.issuperset(e)}
        if len(self.out) == 3:
            colors = {ff[edge(u, v)] for u, v in self.out}
            if len(colors) == 1 and HOLE not in colors:
                a, = colors
                swap(ff, self.out[0][0], a, (a+1) % 3)
        new = {e: c for e, c in ff.items() if self.zone.isdisjoint(e)}
        used = set()
        for u, v in self.out:
            c = ff[edge(u, v)]
            new[edge(self.t, v)] = HOLE if c in used else c
            used.add(c)
        assert sum(c == HOLE for c in new.values()) + (self.patch is not None) <= self.bound
        return graph((p for p in g if p == self.t or p not in self.zone), new), new

    def lift_tietze(self, isomorphism):
        # The smaller graph is T. Translate the expansion certificate.
        assert self.patch is None and len(isomorphism) == 12
        i = isomorphism[self.t]
        num = {j: v for v, j in isomorphism.items()}
        out = sorted(self.out, key=lambda uv: isomorphism[uv[1]])
        assert len(out) == 3 and self.bound >= 2
        for label, (p, q) in zip([i, 12, 13], out):
            num[label] = p
        es = expand(T, i)
        return {edge(num[u], num[v]): int(c) for (u, v), c in zip(es, table()[1][i], strict=True)}

    def lift(self, f):
        new = {e: c for e, c in f.items() if self.t not in e}
        ports = {}
        for u, v in self.out:
            c = f[edge(self.t, v)]
            new[edge(u, v)] = c
            if c != HOLE:
                ports[u] = c
        if self.patch is None:
            unused = iter(sorted(COLORS - set(ports.values())))
            for x in self.group:
                if x not in ports:
                    ports[x] = next(unused)
            for x in self.group:
                u, v = (p for p in self.group if p != x)
                new[edge(u, v)] = ports[x]
        else:
            # Both edges at a degree-two vertex must be ordinary.
            x, y = (ports[p] for p, q in self.out)
            assert x != y
            perm = [x, y, 3-x-y, HOLE]
            new.update({e: perm[c] for e, c in self.patch.items()})
        assert sum(c == HOLE for c in new.values()) <= self.bound
        return new


def labelings(a, i, j):
    if len(a.cycle[i]) > len(a.cycle[j]):
        i, j = j, i
    n, m = len(a.cycle[i]), len(a.cycle[j])
    assert n <= m <= 11
    orders = [(i, j), (j, i)] if n == m else [(i, j)]
    for h, k in orders:
        for p in a.cycle[h]:
            if p not in a.link:
                continue
            for s in (1, -1):
                for t in (1, -1):
                    first, last = a.cycle[h], a.cycle[k]
                    u, v = first.index(p), last.index(a.spoke[p])
                    left = [first[(u+s*x) % n] for x in range(n)]
                    right = [last[(v+t*x) % m] for x in range(m)]
                    word = ''.join('0123456789a'[right.index(a.spoke[x])] if x in a.link else '-'
                                   for x in left)
                    yield (n, m, word), left+right


def dense(a, i, j, stats):
    """Return a local coloring, or a frame requiring a smaller graph."""
    if len(a.cycle[i]) > len(a.cycle[j]):
        i, j = j, i
    vertices = set(a.cycle[i]+a.cycle[j])
    actual = {(u,v): a.f[u,v] for u in vertices for v in a.g[u] if u < v and v in vertices}
    for e in arcs(a, i):
        zone = neighborhood(a.g, e)
        for d in arcs(a, j):
            if zone.isdisjoint(neighborhood(a.g, d)):
                for u, v in (e, d):
                    a.prepare(actual, u, v, (a.color(u)+1) % 3)
                stats['dense free'] += 1
                return actual

    rows = table()[0]
    key, names = next((k, ls) for k, ls in labelings(a, i, j) if k in rows)
    stats['table ' + key[2]] += 1
    ids = {p: x for x, p in enumerate(names)}
    base = skeleton(*key)
    local = {edge(ids[u], ids[v]) for u, v in actual}
    assert set(base) <= local
    ch = tuple(sorted(local-set(base)))
    if ch in rows[key]:
        r = rows[key][ch]
        assert r['action'] not in ('P', 'T')
        cert = r['cert']
    else:
        r = rows[key][()]
        assert r['action'] == 'ordinary'
        cert = r['cert'] + '0'*len(ch)
    patch = {edge(names[u], names[v]): int(c)
             for (u, v), c in zip(base+list(ch), cert, strict=True)}
    if r['action'] != 'reduce':
        return patch
    out = [(u, v) for u in names for v in a.g[u] if v not in ids]
    assert len(out) == 2 and all(a.f[edge(x,y)] == X for x,y in out)
    return Frame(names, out, patch)
