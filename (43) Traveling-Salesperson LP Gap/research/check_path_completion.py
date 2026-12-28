"""Integer interval paths, paired interfaces and walks for path-completion.md."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from random import Random
import re

from check_joint_omissions import comp


def graph(n, T):
    adj = {i: [] for i in range(n)}

    def connect(v, w):
        adj[v].append(w)
        adj[w].append(v)

    def build(sub):
        if isinstance(sub, int):
            return sub
        v = len(adj)
        adj[v] = []
        for side in sub:
            connect(v, build(side))
        return v
    connect(0, build(T))
    assert len(adj) == 2*n-2
    assert all(len(L) == (1 if v < n else 3) for v, L in adj.items())
    return adj


def route(adj, a, b, p=None):
    if a == b:
        return [a]
    for v in adj[a]:
        if v != p:
            P = route(adj, v, b, a)
            if P:
                return [a] + P


def linkset(P):
    return {tuple(sorted(e)) for e in zip(P, P[1:])}


def rank(rows):
    table = {}
    for line in rows:
        a = list(map(F, line))
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in table:
                table[i] = [v/a[i] for v in a]
                break
            a = [v-a[i]*t for v, t in zip(a, table[i])]
    return len(table)


def complete(M, d, y, n, adj, paths, seg, cut, rng):
    # Every copy is one token along its whole route.
    tokens = [(j, k) for j, t in enumerate(y) for k in range(t)]
    owner = {v: j for j in M for v in paths[j]}
    assert len(owner) == sum(len(paths[j]) for j in M)
    assert set(range(n, len(adj))) <= set(owner)
    free = [f for f in cut if M.isdisjoint(cut[f])]
    free_at = {v: f for f in free for v in f}
    assert len(free_at) == 2*len(free)
    for f in cut:
        assert sum(y[j] for j in cut[f]) == d if f not in free else sum(y[j] for j in cut[f]) <= 2*d
    mates = {}
    for f in free:
        cell = defaultdict(list)
        for token in tokens:
            j = token[0]
            if j not in cut[f]:
                continue
            key = []
            for v in f:
                if v in owner:
                    P = paths[owner[v]]
                    q = P.index(v)
                    assert 0 < q < len(P)-1
                    key.append(int(P[q-1] in paths[j]))
                    assert key[-1] != int(P[q+1] in paths[j])
            assert key
            cell[tuple(key)].append(token)
        mates[f] = {}
        for a in list(cell):
            b = tuple(1-i for i in a)
            assert len(cell[a]) == len(cell[b])
            if a[0]:
                continue
            rng.shuffle(cell[b])
            for s, t in zip(cell[a], cell[b]):
                mates[f][s] = t
                mates[f][t] = s
    rows = defaultdict(list)
    for m in M:
        P = paths[m]
        intervals = {}
        for token in tokens:
            j = token[0]
            A = [i for i, v in enumerate(P) if v in paths[j]]
            if len(A) > 1:
                assert A == list(range(min(A), max(A)+1))
                intervals[token] = (min(A), max(A))
        for t, (a, b) in intervals.items():
            if a != 0:
                continue
            R = {t}
            while b+1 < len(P):
                f = free_at[P[b]]
                t = mates[f][t]
                assert intervals[t][0] == b
                b = intervals[t][1]
                R.add(t)
            rows[m].append(R)
        assert len(rows[m]) == d
        assert Counter(t for row in rows[m] for t in row) == Counter(intervals.keys())
        rng.shuffle(rows[m])
    # Permute the rows in each new path to agree on the actual token pairs.
    seen = {next(iter(M))}
    while seen != M:
        for f in free:
            if not all(v in owner for v in f):
                continue
            a, b = (owner[v] for v in f)
            if a not in seen:
                a, b = b, a
            if a not in seen or b in seen:
                continue

            def state(row):
                hit = frozenset(t for t in row if t[0] in cut[f])
                assert len(hit) in (0, 2)
                return hit
            packs = defaultdict(list)
            for row in rows[b]:
                packs[state(row)].append(row)
            rows[b] = [packs[state(row)].pop() for row in rows[a]]
            seen.add(b)
            break
        else:
            raise AssertionError("unreachable selected path")
    out = []
    for i in range(d):
        R = set.union(*(rows[m][i] for m in M))
        N = {j for j, k in R}
        assert len(N) == len(R)
        for f in cut:
            assert len(cut[f] & N) in ((0, 2) if f in free else (1,))
        out.append(tuple(int(j in N) for j in range(len(y))))
    assert [sum(z) for z in zip(*out)] == y
    return out


def groups(root, n, adj, paths):
    out = []
    seq = [(root, None)]
    for v, p in seq:
        side = [u for u in adj[v] if u != p]
        for a, b in combinations(side, 2):
            out.append([j for j, path in enumerate(paths) if a in path and b in path])
        seq += [(u, v) for u in side if u >= n]
    assert len(out) == n and sorted(sum(out, [])) == list(range(len(paths)))
    return out


def example(n, T, names, X, cert, free_test=False):
    E = [tuple(map(int, name)) for name in names]
    assert len(E) == len(X)
    for S in range(1, 1 << (n-1)):
        assert sum(t for (a, b), t in zip(E, X) if ((S >> a) ^ (S >> b)) & 1) >= 6
    adj = graph(n, T)
    paths = [route(adj, *e) for e in E]
    seg = list(map(linkset, paths))
    cut = {(u, v): {j for j, H in enumerate(seg) if (u, v) in H}
           for u, L in adj.items() for v in L if u < v}
    assert all(sum(X[j] for j in h) == 6 for h in cut.values())
    assert rank([[int(j in h) for j in range(len(E))] for h in cut.values()]) == len(E)
    if free_test:
        assert any([names[j] for j, P in enumerate(paths) if v in P and X[j] >= 2] == ["23"]
                   for v in range(n, len(adj)))
        assert X[names.index("23")] == 2
    rng = Random(6538)
    initial = []
    total_m = Counter()
    for block, d, code in cert:
        M = {names.index(name) for name in block.split()}
        total_m.update({j: d for j in M})
        if code:
            y = list(map(int, code))
        else:
            assert all(X[j] >= 2 for j in M)
            y = [d*(2*t-3*(j in M))//9 for j, t in enumerate(X)]
            assert all(9*y[j] == d*(2*t-3*(j in M)) for j, t in enumerate(X))
        assert len(y) == len(X)
        for N in complete(M, d, y, n, adj, paths, seg, cut, rng):
            initial.append([a + (j in M) for j, a in enumerate(N)])
    assert len(initial) == 27
    if free_test:
        assert all(total_m[j] == 3*t for j, t in enumerate(X))
        assert [sum(col) for col in zip(*initial)] == [8*t for t in X]
    else:
        assert all(total_m[j] <= 9*t for j, t in enumerate(X))
    for root in range(n, len(adj)):
        rows = [row[:] for row in initial]
        gr = groups(root, n, adj, paths)
        for g in gr:
            assert sum(X[j] for j in g) == 3
            dist = [sum(row[j] for j in g) for row in rows]
            assert max(dist) <= 2 and dist.count(1) == 18
            add = []
            for j in g:
                t = 12*X[j]-sum(row[j] for row in rows)
                assert t >= 0 and t % 2 == 0
                add.extend([j]*(t//2))
            assert len(add) == dist.count(0)
            for row, t in zip(rows, dist):
                if not t:
                    row[add.pop()] += 2
        assert [sum(col) for col in zip(*rows)] == [12*t for t in X]
        for row in rows:
            assert not any(sum(t for e, t in zip(E, row) if v in e) % 2 for v in range(n))
            assert all(row[j] in (1, 2) for j, t in enumerate(X) if t == 3)
            for remove in gr[:3]:
                assert len(set(comp(n, [e for j, e in enumerate(E) if row[j] and j not in remove]))) == 1
    return 27*(n-2)


def run():
    doc = Path(__file__).with_name("path-completion.md").read_text(encoding="utf-8")
    cert = []
    for line in doc.splitlines():
        if re.match(r"^\| \d", line):
            a, b, c = [s.strip() for s in line.strip("|").split("|")]
            cert.append((a, int(b), c))
    assert len(cert) == 10
    D = re.findall(r"digits of \$3x\$ are \$(\d+)\$", doc)
    assert len(D) == 2
    u = example(8, (2, ((4, 7), ((1, 3), (5, 6)))),
                "02 04 06 13 15 17 23 27 36 46 47 56 57".split(), list(map(int, D[0])),
                [("04 15", 18, ""), ("23 47 56", 9, "")])
    v = example(10, (1, ((4, 8), ((5, 7), ((2, 6), (3, 9))))),
                "01 02 04 15 18 23 26 37 39 46 48 56 57 69 78 79 89".split(),
                list(map(int, D[1])), cert, True)
    print("Path laws", len(cert)+2, "rooted walk rows", u+v, "deletions", 3*(u+v))


if __name__ == "__main__":
    run()
