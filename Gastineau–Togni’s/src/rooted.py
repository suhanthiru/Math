"""Local tests and edge selection constraints for one specified vertex.

The root x has two original incident edges and a single added leaf.
The modified rank sum charges the color of this leaf negatively.
"""
from functools import cache
from itertools import product
import json
from pathlib import Path

from choose import arcs, neighborhood, select
from gaps import base
from rotate import Better, Family, HOLE, X, Y, Z, edge, greedy, potential, proper, swap


def double_switch(a, x, stats):
    """Check the two-step rule with a marked position at the root."""
    A = a.color(x)
    for step in (a.next, a.prev):
        u = step[x]
        p = step[u]
        for d in a.shared.get(p, ()):
            for orient in (a.next, a.prev):
                r = orient[orient[d]]
                if r not in a.link and r not in a.mark:
                    continue
                B = a.color(d)
                stats['double switch attempt'] += 1
                first = a.turn(x, u, 3-A-B, None)
                second = first.turn(x, u, B, None)
                second.spacing()
                raise AssertionError('Double switch must force a decrease')


def six(a, stats):
    """Check pairs of consecutive contacts with consecutive images."""
    for p, q in a.next.items():
        for u, v in product(a.shared.get(p, ()), a.shared.get(q, ())):
            if not a.adj(u, v):
                continue
            stats['six-cycle attempt'] += 1
            ff = a.f.copy()
            A, B = a.color(p), a.color(u)
            a.prepare(ff, p, a.prev[p], 3-A-B)
            a.prepare(ff, u, a.prev[u] if a.next[u] == v else a.next[u], 3-A-B)
            path = [p, a.spoke[p], u, v, a.spoke[q], q, p]
            for i, j in zip(path, path[1:]):
                e = edge(i, j)
                assert ff[e] in (A, B)
                ff[e] = A+B-ff[e]
            Family(a.g, a.leaves, ff)
            raise AssertionError('Six-cycle interchange must force a decrease')


def restricted(a, x, leaf):
    """Improve at a neighbor of x, or eliminate the last nonneutral flank."""
    B = a.f[leaf]
    for g in a.g[x]:
        if g not in a.owner:
            continue
        assert a.spoke[g] == x
        A = a.color(g)
        if A > B:
            ff = a.f.copy()
            a.prepare(ff, g, a.next[g], B)
            ff[edge(g, x)], ff[leaf] = B, A
            raise Better(Family(a.g, a.leaves, ff).f, 'root promotion')
        for step in (a.next, a.prev):
            t = step[g]
            for c, support in a.offers(t):
                if c == B:
                    continue
                ff = a.f.copy()
                a.prepare(ff, g, t, B)
                ff[edge(g, x)], ff[leaf] = B, A
                a.accept(ff, t, c, support)
                ff[edge(g, t)] = A
                raise Better(ff, 'root filling')
            if t not in a.shared:
                continue
            b, = a.shared[t]
            assert g not in a.shared and a.color(b) == B
            # Change the type through tg to B. The old spoke gx
            # becomes a cycle edge, so x is now a mark. All leaf
            # colors are unchanged, and the two types are exchanged.
            new = a.turn(t,g,B,b)
            assert x in new.mark and new.color(x) == B
            return new.f
    return None


def choose_rooted(g, leaves, f, stats, x):
    z, = (p for p in g[x] if p in leaves)
    leaf = edge(x, z)
    assert leaf[1] == z  # padding vertices use fresh, larger numbers

    def score(paint):
        holes, negative_rank = potential(g, paint)
        return holes, negative_rank + 2-paint[leaf]

    ties = 0
    while True:
        greedy(g, f)
        try:
            a = Family(g, leaves, f)
            assert all(len(c) >= 5 for c in a.cycle)
            a.spacing()
            for p in a.mark:
                if p != x and a.color(p) != X:
                    raise Better(a.turn(p, a.next[p], X, None).f, 'promote mark')
            a.ranking(stats, keep_marks=True)
            a.transfer(stats)
            six(a, stats)
            if x in a.mark:
                if a.color(x) != Z:
                    ff = a.turn(x, a.next[x], Z, None).f
                    assert score(ff) == score(f)
                    stats['root mark tie'] += 1
                    f = ff
                    ties += 1
                    assert ties <= 2
                    continue
                double_switch(a, x, stats)
                stats['root marked'] += 1
            else:
                assert x not in a.owner
                ff = restricted(a, x, leaf)
                if ff is not None:
                    assert score(ff) == score(f)
                    stats['root center turn'] += 1
                    f = ff
                    ties += 1
                    assert ties <= 1
                    continue
                stats['root outside'] += 1
            fixed, pairs = select(a, stats, Root(a, x, leaf, stats))
            return a, fixed, pairs
        except Better as change:
            assert proper(g, change.f)
            assert score(change.f) < score(f)
            stats[change.reason] += 1
            f = change.f
            ties = 0


@cache
def gap_rows():
    return json.loads((Path(__file__).resolve().parents[1]/'proofs'/'gaps.json').read_text())


def gap_label(a, g, i, j):
    """Find a row of the four-word table after the allowed relabelings."""
    first, last = a.cycle[i], a.cycle[j]
    assert len(first) <= 11 and len(last) == 5
    n, start = len(first), first.index(g)
    for s, t in product((1, -1), repeat=2):
        left = [first[(start+s*k) % n] for k in range(n)]
        off = last.index(a.spoke[left[2]])
        right = [last[(off+t*k) % 5] for k in range(5)]
        w = ''.join(str(right.index(a.spoke[p])) if p in a.link else '-' for p in left)
        if any(d['word'] == w for d in gap_rows()):
            return w, left+right
    raise AssertionError('Unknown gap word')


class Root:
    """Selection changes needed to avoid x and its neighbors."""
    def __init__(self, a, x, leaf, stats):
        self.a, self.x, self.leaf, self.stats = a, x, leaf, stats
        self.banned = {x, *a.g[x]}
        self.skip = set()
        self.gap = None

    def before(self, dense, links):
        a = self.a
        if self.x in a.mark:
            return
        for g in a.g[self.x]:
            if g not in a.owner:
                continue
            i = a.owner[g]
            assert i not in dense and a.hue[i] != Z
            self.stats['restricted '+str(a.hue[i])] += 1
            if a.hue[i] != X or len(links[i]) < 2 or not a.mark.isdisjoint(a.cycle[i]):
                continue
            if any(step[p] not in a.link and step[step[p]] not in a.link and
                   g not in (step[p],step[step[p]]) for p in links[i] for step in (a.next,a.prev)):
                continue
            j, = {a.link[p] for p in links[i]}
            self.gap = g, i, j
            self.skip.add(i)
            if j in dense or len(a.cycle[i]) == len(a.cycle[j]) == 5:
                self.skip.add(j)
            self.stats['special gap'] += 1

    def active_ok(self, i, p, step):
        a = self.a
        q, r = step[p], step[step[p]]
        if not self.banned.isdisjoint((q, r)):
            return False
        if self.gap is not None:
            _, d, e = self.gap
            if i == e and len(a.cycle[d]) == 5:
                return not (a.link[p] == a.link.get(step[r]) == d)
        return True

    def repair(self, fixed, forbidden, taken):
        """Reverse a fixed choice when it blocks a flank of an end request."""
        a, x = self.a, self.x
        if x not in a.mark:
            return
        for step in (a.next, a.prev):
            p = step[step[x]]
            q = step[p]
            s = step[q]
            e = edge(p, q)
            if e not in forbidden or a.spoke[s] not in taken:
                continue
            r = forbidden[e]
            o, = a.shared[s]
            j = a.owner[o]
            assert a.hue[r] == X and o in fixed[j]
            for orient in (a.next, a.prev):
                v = orient[o]
                if v in fixed[j]:
                    link = orient[v]
                    assert a.link[link] == r
                    u = orient[link]
                    t = orient[u]
                    assert t != o and t not in a.link and u not in a.link
                    fixed[j] = edge(u, t)
                    self.stats['flank repair'] += 1
                    return
            raise AssertionError('Missing witness on the blocking cycle')

    def finish(self, fixed):
        if self.gap is None:
            return
        g, i, j = self.gap
        a = self.a
        if j in fixed:
            zone = neighborhood(a.g, fixed[j])
            fixed[i] = next(e for e in arcs(a, i) if g not in e and
                            zone.isdisjoint(neighborhood(a.g, e)))
            self.stats['postponed gap'] += 1
            return
        # Only a bounded number of positions on D can be linked to E
        # when E is a pentagon. On a larger dense E the first edge works.
        assert j in self.skip
        u = a.next[g]
        choices = [edge(u, a.next[u])] if len(a.cycle[j]) >= 7 else arcs(a, i)
        for e in choices:
            if g in e:
                continue
            zone = neighborhood(a.g, e)
            for other in arcs(a, j):
                if zone.isdisjoint(neighborhood(a.g, other)):
                    fixed[i], fixed[j] = e, other
                    self.stats['joint gap'] += 1
                    return
        self.improve(g, i, j)

    def improve(self, g, i, j):
        """Keep all outside edges, interchanging two colors on at most two paths."""
        a = self.a
        w, name = gap_label(a, g, i, j)
        k = len(w)
        vs = set(name)
        chord = [(l, name.index(a.spoke[u])) for l, u in enumerate(name) if l >= k
                 and a.spoke[u] in vs and l < name.index(a.spoke[u])]
        assert len(chord) <= 1
        # After removing internal edges, each peripheral position is its
        # own leaf in the outside graph. Keep left-side chords separately.
        ff = {e:c for e,c in a.f.items() if not vs.issuperset(e)}
        B = a.f[self.leaf]
        switch = []
        if k < 9 and not chord:
            start = 6 if k == 5 else 10
            used = swap(ff, name[start], X, B)
            switch = [start]+[l for l, u in enumerate(name) if u in used and l != start]
            assert len(switch) <= 2 and 0 not in switch
        row, = (d for d in gap_rows() if d['word'] == w
                and d['chord'] == (list(chord[0]) if chord else [])
                and d['switched'] == switch)
        if row['root']:
            swap(ff, g, X, B)
        for p in a.cycle[i]:
            if a.spoke[p] in vs and p not in a.link:
                ff[edge(p, a.spoke[p])] = X
        palette = [X, B, 3-X-B, HOLE]
        for (p, q), c in zip(base(w)+chord, row['colors'], strict=True):
            ff[edge(name[p], name[q])] = palette[int(c)]
        assert ff.keys() == a.f.keys()
        raise Better(ff, 'gap table '+w)
