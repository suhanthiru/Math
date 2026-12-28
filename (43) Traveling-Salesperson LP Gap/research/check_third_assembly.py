"""Build the 648 rows for input trees with weights in thirds."""
from collections import Counter, defaultdict
from itertools import combinations
from random import Random

from check_joint_omissions import comp
from check_path_completion import graph, groups, linkset, rank, route
from check_third_weights import D, J, LOW, MID, N, mixed, neutral, tensor


def edge(u, v):
    return min(u, v), max(u, v)


def partial(n, adj, links, stats):
    """Each entry of links is a separately named one-third copy."""
    paths = [route(adj, *e) for e in links]
    visits = defaultdict(set)
    for j, path in enumerate(paths):
        for f in linkset(path):
            visits[f].add(j)
    assert len(visits) == 2*n-3 and all(len(A) == 6 for A in visits.values())
    groups_at = {}
    by_direction = defaultdict(list)
    for v in range(n, len(adj)):
        groups_at[v] = []
        for u, w in combinations(adj[v], 2):
            A = frozenset(visits[edge(v, u)] & visits[edge(v, w)])
            assert len(A) == 3
            groups_at[v].append(A)
            by_direction[v, u].append(A)
            by_direction[v, w].append(A)
    switch = set()
    pivots = defaultdict(dict)
    for (v, u), pair in by_direction.items():
        f = edge(v, u)
        if u < n:
            for A in pair:
                pivots[A][f] = min(A)
            continue
        other = by_direction[u, v]
        if set(pair) == set(other):
            continue
        switch.add(f)
        for A in pair:
            (x,) = next(A & B for B in other if len(A & B) == 1)
            pivots[A][f] = x
    assert all(len(t) == 2 for t in pivots.values())
    changed = {A for A, t in pivots.items() if len(set(t.values())) == 2}
    marked = {v for v, G in groups_at.items()
              if sum(A in changed for A in G) == 2
              and all(edge(v, u) in switch for u in adj[v])}
    full = {f for f in switch if all(A in changed
            for z in (f, f[::-1]) for A in by_direction[z])}
    promoted = {f for f in full if set(f) <= marked}
    stats["marked"] += len(marked)
    stats["promoted"] += len(promoted)
    stats["aligned"] += n-3-len(switch)
    r = {}
    for A, end in pivots.items():
        if A in changed:
            h = {i: D if f in promoted else LOW for f, i in end.items()}
            rest, = set(A)-h.keys()
            h[rest] = 3*D-sum(h.values())
        else:
            assert not set(end) & promoted
            h = {j: LOW if j in end.values() else MID for j in A}
        assert sum(h.values()) == 3*D
        r[A] = h

    def table(v, A, B):
        u, = (u for u in adj[v] if set(by_direction[v, u]) == {A, B})
        f = edge(v, u)
        X, Y = sorted(A), sorted(B)
        if f not in switch:
            return neutral([r[A][i] for i in X], [r[B][i] for i in Y])
        x, y = pivots[A][f], pivots[B][f]
        R, S = A-{x} | {y}, B-{y} | {x}
        assert {R, S} == set(by_direction[u, v])
        I, H = [x]+sorted(A-{x}), [y]+sorted(B-{y})
        h = 0
        if f in full and (v in marked) != (u in marked):
            def sign(G, label):
                t, = (j for g, j in pivots[G].items() if g != f)
                return 1 if label == t else -1
            h = (sign(A, I[1])*sign(B, H[1])-sign(R, I[1])*sign(S, H[1]))*(D//8)
            if u in marked:
                h = -h
            stats["adjusted"] += int(h != 0)
        K = mixed([r[A][i] for i in I], [r[B][j] for j in H],
                  [r[R][i] for i in [y]+I[1:]], [r[S][j] for j in [x]+H[1:]], h)
        return [[K[I.index(i)][H.index(j)] for j in Y] for i in X]

    # Each node reconstructs its pair tables independently on all three edges.
    rows = {}
    for v, G in groups_at.items():
        K = [table(v, G[i], G[(i+1) % 3]) for i in J]
        T = tensor(K)
        L = []
        for z, c in T.items():
            L += [frozenset(sorted(G[i])[z[i]] for i in J)]*c
        for A in G:
            for j in A:
                L += [A-{j}]*r[A][j]
        assert len(L) == N
        rows[v] = L

    out = rows[n].copy()
    todo = [(n, None)]
    for v, prev in todo:
        for u in adj[v]:
            if u < n or u == prev:
                continue
            todo.append((u, v))
            H = visits[edge(v, u)]
            avail = defaultdict(list)
            for z in rows[u]:
                avail[z & H].append(z)
            for j, z in enumerate(out):
                q = avail[z & H].pop()
                assert q & z == z & H
                out[j] = z | q
            assert not any(avail.values())
    assert all(sum(j in z for z in out) == 8*D for j in range(len(links)))
    for z in set(out):
        absent = []
        for f, h in visits.items():
            assert len(z & h) in (0, 2)
            if not z & h:
                absent.extend(f)
        assert len(absent) == len(set(absent))
    return out, paths


def finish(n, adj, links, out, paths, root):
    """Return 648 walks as Counters of undirected links."""
    gr = groups(root, n, adj, paths)
    rows = [Counter(links[j] for j in z) for z in out]
    for g in gr:
        assert len(g) == 3
        miss = [j for j, z in enumerate(out) if not z.intersection(g)]
        assert len(miss) == 6*D
        for j, label in zip(miss, g*(2*D)):
            rows[j][links[label]] += 2
    return gr, rows


def check(n, tree, links, stats, all_roots=False):
    adj = graph(n, tree)
    out, paths = partial(n, adj, links, stats)
    roots = range(n, len(adj)) if all_roots else [n]
    X = Counter(links)
    assert len(links) == 3*n and max(X.values()) <= 3
    for root in roots:
        gr, rows = finish(n, adj, links, out, paths, root)
        assert len(rows) == N
        total = Counter()
        units = {e for e, k in X.items() if k == 3}
        for row in rows:
            total.update(row)
            deg = Counter()
            for e, k in row.items():
                assert 1 <= k <= 2
                for v in e:
                    deg[v] += k
            assert len(deg) == n and all(k % 2 == 0 for k in deg.values())
            assert units <= row.keys()
            for h in gr[:3]:
                assert len(set(comp(n, row.keys()-{links[j] for j in h}))) == 1
                stats["deletions"] += 1
            stats["walks"] += 1
        assert total == {e: 12*D*k for e, k in X.items()}


def random_data(n, rng):
    leaves = list(range(1, n))
    while len(leaves) > 1:
        rng.shuffle(leaves)
        leaves.append((leaves.pop(), leaves.pop()))
    tree, = leaves
    adj = graph(n, tree)
    tips = [[0] for _ in range(6)]
    todo = [(n, 0, list(range(6)))]
    for v, p, labels in todo:
        if v < n:
            for j in labels:
                tips[j].append(v)
            continue
        fresh = list(range(len(tips), len(tips)+3))
        tips.extend([[], [], []])
        a, b = (w for w in adj[v] if w != p)
        rng.shuffle(labels)
        todo.extend([(a, v, labels[:3]+fresh), (b, v, labels[3:]+fresh)])
    return tree, [edge(*pair) for pair in tips]


def run():
    stats = Counter()
    tree = (1, ((((2, 6), (3, 9)), (5, 7)), (4, 8)))
    names = "01 02 04 15 18 23 26 37 39 46 48 56 57 69 78 79 89".split()
    X = list(map(int, "31221231313131111"))
    E = [tuple(map(int, e)) for e in names]
    adj = graph(10, tree)
    seg = [linkset(route(adj, *e)) for e in E]
    assert rank([[int(f in h) for h in seg] for f in set.union(*seg)]) == len(E)
    check(10, tree, [e for e, k in zip(E, X) for _ in range(k)], stats, True)
    rng = Random(273014)
    for n in [3, 4, 5, 6, 8, 10]+[24]*20:
        tree, links = random_data(n, rng)
        check(n, tree, links, stats)
    assert all(stats[key] for key in ("marked", "promoted", "aligned", "adjusted"))
    print("Third-weight assembly", dict(stats))


if __name__ == "__main__":
    run()
