"""Two complete enumerations and a 27-row certificate for local-angles.md."""
from collections import Counter
from itertools import product, combinations_with_replacement
from pathlib import Path
import re

from check_path_completion import graph, route, rank, linkset


def local(n, adj, seg, cut):
    def edge(u, v):
        return tuple(sorted((u, v)))

    def subtree(v, parent, state):
        arcs = [edge(v, u) for u in adj[v]]
        angle = [sorted(cut[arcs[i-1]] & cut[arcs[i-2]]) for i in range(3)]
        outcomes = list(product(*angle))
        for group in angle:
            outcomes.extend(combinations_with_replacement(group, 2))
        for z in outcomes:
            def interface(u):
                return tuple(sorted(j for j in z if edge(v, u) in seg[j]))
            if parent is not None and interface(parent) != state:
                continue
            assert all(len(interface(u)) in (0, 2) for u in adj[v])
            children = [list(subtree(u, v, interface(u)))
                        for u in adj[v] if u != parent and u >= n]
            for selected in product(*children):
                counts = Counter(z)
                for w in selected:
                    counts |= w
                yield counts
    rows = [tuple(c[j] for j in range(len(seg))) for c in subtree(n, None, ())]
    assert len(set(rows)) == len(rows)
    return set(rows)


def by_degrees(n, E, cut, adj):
    rows = set()
    for z in product(range(2), repeat=len(E)):
        deg = [sum(t for t, e in zip(z, E) if i in e) for i in range(n)]
        if any(t not in (0, 2) for t in deg):
            continue
        possible = [j for j, (a, b) in enumerate(E) if deg[a] == deg[b] == 0]
        for d in product((0, 2), repeat=len(possible)):
            y = list(z)
            for j, t in zip(possible, d):
                y[j] += t
            loads = {f: sum(y[j] for j in J) for f, J in cut.items()}
            if any(t not in (0, 2) for t in loads.values()):
                continue
            missed = [v for f, t in loads.items() if t == 0 for v in f]
            if len(set(missed)) == len(missed):
                rows.add(tuple(y))
    return rows


def run():
    n = 8
    adj = graph(n, (2, ((4, 7), ((1, 3), (5, 6)))))
    names = "02 04 06 13 15 17 23 27 36 46 47 56 57".split()
    E = [tuple(map(int, e)) for e in names]
    X = list(map(int, "3213212111331"))
    seg = [linkset(route(adj, *e)) for e in E]
    cut = {(u, v): {j for j, S in enumerate(seg) if (u, v) in S}
           for u in adj for v in adj[u] if u < v}
    assert all(sum(X[j] for j in J) == 6 for J in cut.values())
    assert rank([[int(j in J) for j in range(len(E))] for J in cut.values()]) == len(E)
    rows = local(n, adj, seg, cut)
    assert rows == by_degrees(n, E, cut, adj) and len(rows) == 39
    A, B, C, D = (adj[i][0] for i in (0, 4, 1, 5))
    L, = set(adj[A]) & set(adj[B])
    R, = set(adj[C]) & set(adj[D])
    assert L in adj[R]
    terms = [(B, "46"), (C, "17"), (R, "17"), (R, "36"),
             (L, "06"), (L, "17"), (A, "27")]
    for v, name in terms:
        assert X[names.index(name)] == 1 and v in route(adj, *E[names.index(name)])
    vals = []
    for y in rows:
        misses = [f for f, J in cut.items() if not any(y[j] for j in J)]
        inactive = set(sum(misses, ()))
        d = sum(i in inactive for i in (1, 5, 6)) + (tuple(sorted((C, R))) in misses)
        vals.append(d + sum(y[names.index(name)] for v, name in terms if v in inactive))
    assert min(vals) == 1 and 4*3+2*len(terms) == 26 < 27
    doc = Path(__file__).with_name("local-angles.md").read_text(encoding="utf-8")
    law = [tuple(map(int, s)) for m, s in re.findall(r"^\| (\d+) \| ([012]+) \|$", doc, re.M)
           for _ in range(int(m))]
    assert len(law) == 27 and set(law) <= rows
    assert [sum(t) for t in zip(*law)] == [8*a for a in X]
    print("Local and global rows", len(rows), "min price", min(vals),
          "proportional target 26/27", "law rows", len(law))


if __name__ == "__main__":
    run()
