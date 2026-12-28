"""Incidence groups at all cities, unit witnesses, and small light-cut systems."""
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations
from random import Random


def cuts_ok(V, E):
    # Verify two units of flow from one fixed root to every vertex.
    root = min(V)
    cap = {i: defaultdict(Q) for i in V}
    for u, v, z in E:
        assert 0 < z <= 1 and u != v
        cap[u][v] += z
        cap[v][u] += z
    assert all(sum(row.values()) == 2 for row in cap.values())
    for target in V-{root}:
        flow = Q(0)
        g = {i: dict(row) for i, row in cap.items()}
        while flow < 2:
            pred = {root: None}
            queue = deque([root])
            while queue and target not in pred:
                v = queue.popleft()
                for u, z in g[v].items():
                    if z > 0 and u not in pred:
                        pred[u] = v
                        queue.append(u)
            assert target in pred
            path = []
            u = target
            while u != root:
                path.append((pred[u], u))
                u = pred[u]
            f = min(g[i][j] for i, j in path)
            flow += f
            for i, j in path:
                g[i][j] -= f
                g[j][i] += f


def is_cut(V, E, marked):
    adj = {v: [] for v in V}
    for j, (u, v, z) in enumerate(E):
        adj[u].append((v, j in marked))
        adj[v].append((u, j in marked))
    col, todo = {min(V): 0}, [min(V)]
    while todo:
        v = todo.pop()
        for u, c in adj[v]:
            if u not in col:
                todo.append(u)
            assert col.setdefault(u, col[v] ^ c) == col[v] ^ c
    assert len(col) == len(V)


def split(n, base):
    old = list(base)
    E = list(base)
    witness = []
    counter = n
    live = set(range(n))

    def mass(S):
        return sum(E[j][2] for j in S)

    def fresh():
        nonlocal counter
        i = counter
        counter += 1
        live.add(i)
        return i

    def expand(v, G, aux):
        if len(G) == 1:
            return
        # Make a nested binary hierarchy on every group of weight <= 1.
        if not aux:
            A = []
            for j in G:
                if not A or mass(A[-1])+E[j][2] > 1:
                    A.append([])
                A[-1].append(j)
        else:
            A = [G[:-1], G[-1:]]
        m = len(A)
        A += [H for H in aux if H]
        t = list(map(mass, A))
        k = len(A)
        assert sum(t) == 2 and max(t) <= 1
        L = [fresh() for _ in A]
        R = [fresh() for _ in range(m)]
        live.remove(v)
        for i, H in enumerate(A):
            for j in H:
                a, b, z = E[j]
                assert v in (a, b)
                E[j] = L[i], a if b == v else b, z
        filler = [[] for i in range(m)]
        shares = []
        for i, x in enumerate(t):
            if i < m:
                shares.append([(L[i], (1-x)/(2-x)), (R[i], 1/(2-x))])
            else:
                shares.append([(L[i], Q(1))])
        for a, b in combinations(range(k), 2):
            w = (2-t[a]-t[b])/(k-2) if k > 2 else Q(1)
            for u, x in shares[a]:
                for v1, y in shares[b]:
                    if not w*x*y:
                        continue
                    if a < m and u == L[a]:
                        filler[a].append(len(E))
                    if b < m and v1 == L[b]:
                        filler[b].append(len(E))
                    E.append((u, v1, w*x*y))
        for i in range(m):
            mark = len(E)
            E.append((L[i], R[i], Q(1)))
            witness.append((A[i], mark, filler[i]))
            expand(L[i], A[i], [[mark], filler[i]])

    for v in range(n):
        ids = [j for j, (a, b, _) in enumerate(old) if v in (a, b)]
        expand(v, ids, [])
    assert len(live) <= n+3*len(witness)
    cuts_ok(live, E)
    for G, mark, F in witness:
        assert E[mark][2] == 1 and mass(G)+mass(F) == 1
        is_cut(live, E, set(G+[mark]+F))
    assert [x[2] for x in E[:len(old)]] == [x[2] for x in old]
    return len(live), len(witness)


def laminar():
    rng = Random(130)
    checked = branches = 0
    for n in range(3, 9):
        E = list(combinations(range(n), 2))
        masks = list(range(1, 1 << (n-1)))
        for _ in range(32):
            Z = defaultdict(Q)
            for q in (Q(3, 5), Q(1, 4), Q(3, 20)):
                P = rng.sample(range(n), n)
                for i, j in zip(P, P[1:]):
                    Z[min(i, j), max(i, j)] += q
            Y = [2-sum(x for e, x in Z.items() if i in e) for i in range(n)]
            groups = []
            for S in masks:
                w = sum(x for (a, b), x in Z.items() if (S >> a ^ S >> b) & 1)
                d = sum(y for i, y in enumerate(Y) if S >> i & 1)
                assert abs(1-d) <= w-1
                checked += 1
                if 2*w < 3:
                    H = {i for i, y in enumerate(Y) if y and bool(S >> i & 1) == (d <= 1)}
                    assert sum(Y[i] for i in H) > Q(1, 2)
                    groups.append(H)
                    branches += 1
            for A, B in combinations(groups, 2):
                assert not (A & B) or A <= B or B <= A
    return checked, branches


if __name__ == "__main__":
    for n in (4, 6, 8):
        print("cities, groups", split(n, [(u, v, Q(2, n-1)) for u, v in combinations(range(n), 2)]))
    print("fractional tree cuts and light cuts", laminar())
