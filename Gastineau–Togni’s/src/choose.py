"""Simultaneous selection on a stabilized family of alternating cycles."""
from collections import defaultdict
from itertools import chain
from rotate import X, Y, Z, edge


def neighborhood(g, e):
    return {e[0], e[1], *g[e[0]], *g[e[1]]}


def arcs(a, i):
    for p in a.cycle[i]:
        yield edge(p, a.next[p])


def arrows(a, active):
    """Bicolor the union of two matchings, then choose one side."""
    adj = defaultdict(list)
    for i in active:
        p, q = [p for p in a.cycle[i] if p in a.link][:2]
        adj[p].append(q)
        adj[q].append(p)
    for p in adj:
        if a.spoke[p] in adj:
            adj[p].append(a.spoke[p])
    col = {}
    for p in adj:
        if p in col:
            continue
        todo = [p]
        col[p] = True
        while todo:
            x = todo.pop()
            for y in adj[x]:
                if y not in col:
                    col[y] = not col[x]
                    todo.append(y)
                assert col[x] != col[y]
    chosen = {a.owner[p]: a.link[p] for p in col if col[p]}
    assert chosen.keys() == set(active)
    return chosen


def select(a, stats, root=None):
    """Return a map to cycle edges and a list of isolated dense pairs."""
    links = [[p for p in ring if p in a.link] for ring in a.cycle]
    dense = {i: a.link[links[i][0]] for i, ring in enumerate(a.cycle)
             if all(p in a.link or a.next[p] in a.link for p in ring)}
    banned = set()
    if root is not None:
        banned = root.banned
        root.before(dense, links)
        for i in root.skip:
            dense.pop(i, None)
    sparse = [i for i in range(len(a.cycle)) if i not in dense and
              (root is None or i not in root.skip)]
    fixed, pending, forbidden = {}, {}, {}
    active = []

    def alternatives(i, down):
        # A maximal run of at least two downward contacts. Return False
        # when down is independent so the caller can choose immediately.
        if len(down) == len(a.cycle[i]):
            pending[i] = list(arcs(a, i))
            stats['whole run'] += 1
            return True
        for p in a.cycle[i]:
            if p not in down or a.prev[p] in down or a.next[p] not in down:
                continue
            q = a.next[p]
            while a.next[q] in down:
                q = a.next[q]
            pending[i] = [edge(a.prev[p], p), edge(q, a.next[q])]
            u, = a.shared[p]
            v, = a.shared[q]
            assert a.owner[u] == a.owner[v]
            if a.adj(u, v):
                forbidden[edge(u, v)] = i
                stats['forbidden edge'] += 1
            stats['boundary alternatives'] += 1
            return True
        return False

    for i in sparse:
        if a.hue[i] != X:
            continue
        ring = a.cycle[i]
        marks = [p for p in ring if p in a.mark]
        if marks:
            v = marks[0]
            fixed[i] = next(edge(step[v], step[step[v]]) for step in (a.next, a.prev)
                            if banned.isdisjoint((step[v], step[step[v]])))
            stats['marked choice'] += 1
        elif len(links[i]) >= 2:
            active.append(i)
        else:
            down = {p for p in ring if p in a.shared}
            if not alternatives(i, down):
                fixed[i] = next(e for e in arcs(a, i) if banned.isdisjoint(e) and
                                all(p not in down and p not in a.link for p in e))

    target = arrows(a, active)
    stats['active choice'] += len(active)
    witness = {}
    for i in active:
        p, step = next((p, step) for step in (a.next, a.prev) for p in links[i]
                       if a.link[p] == target[i] and step[p] not in a.link and
                       step[step[p]] not in a.link and
                       (root is None or root.active_ok(i,p,step)))
        q = step[p]
        fixed[i] = edge(q, step[q])
        witness[i] = p

    def centers(e):
        return {a.spoke[p] for p in e if p in a.shared}

    for i, j in target.items():
        if i < j and target.get(j) == i and centers(fixed[i]) and centers(fixed[j]):
            avoid = a.spoke[witness[i]]
            p = next(p for p in links[j] if p != avoid and a.link[p] == i)
            fixed[j] = edge(p, a.next[p] if a.next[p] != avoid else a.prev[p])
            stats['mutual repair'] += 1

    if root is not None:
        root.finish(fixed)
        root.repair(fixed, forbidden,
                    set(chain.from_iterable(centers(e) for e in fixed.values())))
    taken = set(chain.from_iterable(centers(e) for e in fixed.values()))
    stats['fixed center'] += len(taken)
    for rank in (Y, Z):
        for i in sparse:
            if a.hue[i] != rank:
                continue
            down = {p for p in a.cycle[i] if any(a.color(q) > rank for q in a.shared.get(p, ()))}
            if alternatives(i, down):
                continue
            fixed[i] = next(e for e in arcs(a, i) if e not in forbidden and banned.isdisjoint(e) and
                            a.mark.isdisjoint(e) and down.isdisjoint(e)
                            and centers(e).isdisjoint(taken))
            taken.update(centers(fixed[i]))
    for rank in (Y, X):
        for i in pending:
            if a.hue[i] == rank:
                fixed[i] = next(e for e in pending[i] if centers(e).isdisjoint(taken))
                taken.update(centers(fixed[i]))

    pairs = []
    for i, j in dense.items():
        if j in dense:
            assert dense[j] == i
            if i < j:
                pairs.append((i, j))
        else:
            forbidden_zone = neighborhood(a.g, fixed[j])
            fixed[i] = next(e for e in arcs(a, i) if neighborhood(a.g, e).isdisjoint(forbidden_zone))
            stats['dense to sparse'] += 1

    assert len(fixed) + 2*len(pairs) == len(a.cycle)
    used = set()
    for i, e in fixed.items():
        assert a.owner[e[0]] == i and a.adj(*e) and a.mark.isdisjoint(e)
        assert banned.isdisjoint(e)
        zone = neighborhood(a.g, e)
        assert used.isdisjoint(zone)
        used.update(zone)
    return fixed, pairs
