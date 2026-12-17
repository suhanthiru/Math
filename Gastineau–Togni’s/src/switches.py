"""Targeted tests of the switching lemmas on minimum partial edge colorings.

Not used for the proof. This code works with actual (partially colored)
undirected graphs. No cycle disjointness or packing constraint is supplied
to the optimizer. The cycle decomposition and claims are checked afterwards.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import random

import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from exact import edges

X, Y, Z, HOLE = range(4)
HUES = {X, Y, Z}
stats = Counter()


def edge(p, q):
    return (p, q) if p < q else (q, p)


def complete(h):
    """Label the old vertices 0..n-1, then add fresh leaves."""
    g = nx.convert_node_labels_to_integers(h, ordering='sorted')
    n = len(g)
    assert nx.is_connected(g) and max(dict(g.degree).values()) <= 3
    for x in range(n):
        for _ in range(3-g.degree(x)):
            g.add_edge(x, len(g))
    return g, n


class Optimizer:
    """Exact lexicographic minimization. The first objective is resistance."""

    def __init__(self, g, n, rng):
        self.pool = pool = IDPool()
        self.s = Solver(name="g4")
        self.g, self.n = g, n
        self.es = es = edges(g)
        rng.shuffle(es)
        self.a = a = {e: [pool.id() for _ in range(4)] for e in es}
        for e in es:
            self.s.add_clause(a[e])
            for x, y in combinations(a[e], 2):
                self.s.add_clause([-x, -y])
            if e[1] >= n:
                self.s.add_clause([-a[e][HOLE]])
        for x in range(n):
            for p, q in combinations(g[x], 2):
                for i in HUES:
                    self.s.add_clause([-a[edge(x,p)][i], -a[edge(x,q)][i]])
        self.holes = [a[e][HOLE] for e in es if e[1] < n]
        self.types = defaultdict(list)
        # h_e,C -> hole at e and both ends see color C. Maximization makes
        # all possible h_e,C true for each objective in turn.
        for p, q in es:
            if q >= n:
                continue
            for i in (X, Y):
                t = pool.id()
                self.types[i].append(t)
                self.s.add_clause([-t, a[p,q][HOLE]])
                for x in p, q:
                    self.s.add_clause([-t] + [a[edge(x,z)][i] for z in g[x]])

    def clauses(self, literals, k, lower=False):
        mk = CardEnc.atleast if lower else CardEnc.atmost
        return mk(lits=literals, bound=k, vpool=self.pool).clauses

    def test(self, clauses):
        u = self.pool.id()
        self.s.append_formula([[-u] + c for c in clauses])
        ok = self.s.solve(assumptions=[u])
        self.s.add_clause([u if ok else -u])
        return ok

    def model(self):
        assert self.s.solve()
        sol = set(self.s.get_model())
        return {e: next(i for i, u in enumerate(v) if u in sol)
                for e, v in self.a.items()}

    def optimum(self, samples):
        s = self.s
        r = next(k for k in range(len(self.holes)+1)
                 if self.test(self.clauses(self.holes, k)))
        if r == 0:
            return
        yield self.model(), (r,)
        totals = [r]
        for i in (X,Y):
            k = next(k for k in range(r-sum(totals[1:]), -1, -1)
                     if self.test(self.clauses(self.types[i], k, True)))
            totals.append(k)
        for _ in range(samples):
            if not s.solve():
                break
            f = self.model()
            yield f, tuple(totals)
            # Seek a new set of holes. This avoids sampling just the
            # permutation of colors on a long unrelated two-color circuit.
            s.add_clause([-self.a[e][HOLE] for e in self.es if f[e] == HOLE])


class Cycles:
    def __init__(self, g, n, f):
        self.g, self.n, self.f = g, n, f
        assert set(f.values()) <= HUES | {HOLE}
        self.hue, self.owner, self.spoke, self.hole, self.cyc = [], {}, {}, [], []
        self.inc = inc = {}
        for p in g:
            a = {f[edge(p,q)]: q for q in g[p]}
            assert len(a) == g.degree(p)
            if p >= n:
                assert HOLE not in a
            inc[p] = a
        for u, v in sorted(f):
            if f[u,v] != HOLE:
                continue
            m = (inc[u].keys() & inc[v].keys()) & HUES
            assert len(m) == 1
            a = next(iter(m))
            i = len(self.cyc)
            path = [u]
            p, color = u, next(iter((inc[u].keys() & HUES) - {a}))
            while p != v:
                q = inc[p][color]
                assert q not in path and q < n
                path.append(q)
                color = 3 - a - color
                p = q
            assert len(path) >= 3 and len(path) % 2 == 1 and color not in inc[v]
            for p in path:
                assert p not in self.owner and a in inc[p]
                self.owner[p], self.spoke[p] = i, inc[p][a]
            self.hue.append(a)
            self.cyc.append(path)
            self.hole.append((u,v))
        self.link, self.center, self.mark = {}, {}, set()
        for p, z in self.spoke.items():
            if z >= n:
                self.mark.add(p)
            elif z in self.owner and self.owner[p] != self.owner[z]:
                self.link[p] = self.owner[z]
                assert self.spoke[z] == p and self.rank(p) == self.rank(z)
            elif z not in self.owner:
                others = [q for q in g[z] if q in self.owner and q != p]
                if others:
                    self.center[p] = others
                    for q in others:
                        assert self.spoke[q] == z and self.rank(q) != self.rank(p)
        self.counts = (len(self.cyc), self.hue.count(X), self.hue.count(Y))

    def rank(self, p):
        return self.hue[self.owner[p]]

    def adjacent(self, p, q):
        c = self.cyc[self.owner[p]]
        return self.owner.get(q) == self.owner[p] and (c.index(p)-c.index(q)) % len(c) in (1,len(c)-1)

    def prepare(self, f, p, q, missing):
        """Move the hole to pq, missing the prescribed color at p."""
        c = self.cyc[self.owner[p]]
        j = c.index(p)
        inc = 1 if c[(j+1) % len(c)] == q else -1
        assert c[(j+inc) % len(c)] == q
        f[edge(p,q)] = HOLE
        a, b = self.rank(p), missing
        assert a != b
        for k in range(1, len(c)):
            x,y = c[(j+k*inc)%len(c)], c[(j+(k+1)*inc)%len(c)]
            f[edge(x,y)] = b
            b = 3-a-b

    def switch(self, p, q, color, t=None):
        """Prepare one or two holes, then make a single type switch."""
        f = self.f.copy()
        z = self.spoke[p]
        self.prepare(f, p, q, color)
        if t is not None:
            c = self.cyc[self.owner[t]]
            w = c[(c.index(t)+1)%len(c)]
            old = self.rank(p)
            self.prepare(f, t, w, old if t != z else color)
            if t != z:
                f[edge(t,z)] = old
        f[edge(p,z)] = color
        out = Cycles(self.g, self.n, f)
        assert out.counts[0] == self.counts[0]
        assert out.rank(p) == color and out.spoke[p] == z
        c = self.cyc[self.owner[p]]
        assert all(out.owner[p] == out.owner[u] for u in c if self.adjacent(p,u))
        assert out.owner[q] == out.owner[self.spoke[q]]
        changed = {self.owner[p]}
        if t is not None:
            changed.add(self.owner[t])
            assert out.rank(t) == (color if t == z else self.rank(p))
        for i, d in enumerate(self.cyc):
            if i not in changed:
                j = out.owner[d[0]]
                assert out.cyc[j] == d and out.hue[j] == self.hue[i]
        out.rules(False)
        return out

    def rules(self, lex):
        for i, c in enumerate(self.cyc):
            for j, p in enumerate(c):
                q, t = c[(j+1)%len(c)], c[(j+2)%len(c)]
                if p in self.link or p in self.mark:
                    if lex:
                        assert self.rank(p) == X
                    for u in (q,t):
                        assert u not in self.mark
                        if u in self.link:
                            assert p in self.link and self.link[p] == self.link[u]
                    if q in self.link:
                        assert not self.adjacent(self.spoke[p],self.spoke[q])
                if p in self.link or p in self.mark or q in self.link or q in self.mark:
                    assert p not in self.center and q not in self.center
                for u in self.center.get(p, []):
                    for v in self.center.get(q, []):
                        assert self.rank(u) == self.rank(v)
                        if lex and self.rank(u) > self.rank(p):
                            assert self.owner[u] == self.owner[v]
                        if self.owner[u] == self.owner[v]:
                            continue
                        for a,b in ((u,v),(v,u)):
                            d = self.cyc[self.owner[a]]
                            for k in (-2,2):
                                w = d[(d.index(a)+k)%len(d)]
                                assert w not in self.mark
                                if w in self.link:
                                    stats['transfer_to_link'] += 1
                                    assert self.link[w] == self.owner[b]

    def exercise(self, lex):
        self.rules(lex)
        stats['lex' if lex else 'minimum'] += 1
        stats['defects'] += len(self.cyc)
        stats['triangles'] += sum(len(c)==3 for c in self.cyc)
        stats['three_types'] += len(set(self.hue)) == 3
        for i, c in enumerate(self.cyc):
            for j,p in enumerate(c):
                for k in (-1,1):
                    q = c[(j+k) % len(c)]
                    if p in self.mark or p in self.link:
                        for color in sorted(HUES - {self.rank(p)}):
                            self.switch(p,q,color,self.spoke[p] if p in self.link else None)
                            stats['link' if p in self.link else 'leaf'] += 1
                    for t in self.center.get(p,[]):
                        out = self.switch(p,q,self.rank(t),t)
                        stats['center'] += 1
                        if len(self.center[p]) == 2:
                            stats['triple'] += 1
                        for d in self.center.get(q,[]):
                            if self.owner[d] != self.owner[t]:
                                assert out.link[d] == out.owner[q]
                                stats['transfer'] += 1
                            elif lex and self.rank(t) > self.rank(p):
                                stats['down_run'] += 1


def subdivided(h, index=0):
    h = h.copy()
    p,q = edges(h)[index]
    h.remove_edge(p,q)
    h.add_edge(len(h),p)
    h.add_edge(len(h)-1,q)
    return h


def stars():
    for a in [nx.complete_graph(4), nx.complete_bipartite_graph(3,3),
              nx.cubical_graph(), nx.petersen_graph()]:
        for k in (2,3):
            g = nx.empty_graph(1)
            for _ in range(k):
                g = nx.disjoint_union(g,subdivided(a))
                g.add_edge(0,len(g)-1)
            yield g


def branch(h, v, side):
    g = nx.disjoint_union(h,subdivided(side))
    g.add_edge(v,len(g)-1)
    return g


def cores():
    """Include both snark-derived cores and one-vertex subdivisions."""
    p = nx.petersen_graph()
    for k in (1,2):
        for sub in combinations(edges(p),k):
            g = p.copy()
            g.remove_edges_from(sub)
            if min(dict(g.degree).values()) == 2:
                yield g
    yield nx.convert_node_labels_to_integers(p.subgraph(range(1,10)))
    for h in [nx.complete_graph(4), nx.complete_bipartite_graph(3,3), nx.petersen_graph()]:
        yield subdivided(h)


def tests():
    yield from stars()
    for h in cores():
        yield h
        ports = [v for v in h if h.degree(v)==2]
        for i,vertices in enumerate([ports,ports[:2]]):
            g = h.copy()
            for p in vertices:
                g = branch(g,p,nx.complete_graph(4) if i else nx.complete_bipartite_graph(3,3))
            yield g
    for n in range(4,15,2):
        for line in Path(f'results/c{n}.g6').read_bytes().splitlines():
            yield nx.from_graph6_bytes(line)


def run(graphs, samples):
    rng = random.Random(171110906)
    examples = {}
    for h in graphs:
        g, n = complete(h)
        o = Optimizer(g,n,rng)
        stats['inputs'] += 1
        try:
            for f, objective in o.optimum(samples):
                w = Cycles(g,n,f)
                assert w.counts[:len(objective)] == objective
                before = stats.copy()
                w.exercise(len(objective)==3)
                for key in ('leaf','link','triple','transfer','transfer_to_link','down_run'):
                    if stats[key] > before[key] and key not in examples:
                        examples[key] = dict(n=n, edges=edges(g),
                            colors=''.join(str(f[e]) for e in edges(g)),
                            objective=objective, cycles=w.cyc, hues=w.hue)
                        print('sample', key, n, objective, w.cyc, w.hue, flush=True)
        except Exception:
            print('failed', nx.to_graph6_bytes(h,header=False).decode(), objective, f)
            raise
        finally:
            o.s.delete()
    import json
    Path('proofs/switches.json').write_text(json.dumps(examples,sort_keys=True)+'\n',encoding='ascii',newline='\n')
    for k in sorted(stats):
        print(k,stats[k])


if __name__ == '__main__':
    run(tests(), 3)
