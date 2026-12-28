"""Exact local check for third-weights.md. No external packages."""
from collections import Counter
from itertools import product

J = range(3)
D = 24
N = 27*D
LOW = D//2
MID = 5*D//4
HIGH = 2*D


def transport(rows, cols, lo, hi):
    """An integral three-by-three transportation table with cell bounds."""
    assert sum(rows) == sum(cols)
    s, t = 6, 7
    cap = [[0]*8 for _ in range(8)]
    for i in J:
        cap[s][i] = rows[i]-sum(lo[i])
        cap[i+3][t] = cols[i]-sum(lo[j][i] for j in J)
        for j in J:
            cap[i][j+3] = hi[i][j]-lo[i][j]
    assert min(map(min, cap)) >= 0
    while sum(cap[s]):
        pred = [-1]*8
        pred[s] = s
        queue = [s]
        for v in queue:
            for w, c in enumerate(cap[v]):
                if c and pred[w] < 0:
                    pred[w] = v
                    queue.append(w)
            if pred[t] >= 0:
                break
        assert pred[t] >= 0
        path = []
        w = t
        while w != s:
            path.append((pred[w], w))
            w = pred[w]
        f = min(cap[i][j] for i, j in path)
        for i, j in path:
            cap[i][j] -= f
            cap[j][i] += f
    return [[lo[i][j]+cap[j+3][i] for j in J] for i in J]


def tensor(edges):
    """K01, K12 and K20 are the three desired pair tables."""
    K, L, M = edges
    A, B = M, list(zip(*L))
    assert min(min(map(min, E)) for E in edges) >= 0
    lo = [[max(0, K[i][j]-sum(min(A[k][i], B[k][j]) for k in (1, 2)))
           for j in J] for i in J]
    hi = [[K[i][j]-max(0, *(A[k][i]+B[k][j]-sum(A[k]) for k in (1, 2)))
           for j in J] for i in J]
    Z = transport(A[0], B[0], lo, hi)
    U = [[K[i][j]-Z[i][j] for j in J] for i in J]
    Y = transport(A[1], B[1], [[0]*3 for _ in J], U)
    X = [[U[i][j]-Y[i][j] for j in J] for i in J]
    T = {(i, j, k): (Z, Y, X)[k][i][j] for i, j, k in product(J, repeat=3)}
    assert min(T.values()) >= 0 and sum(T.values()) == 18*D
    for i in J:
        a = [[0]*3 for _ in J]
        for v, w in T.items():
            a[v[i]][v[(i+1) % 3]] += w
        assert a == edges[i]
    return T


def neutral(r, s):
    # Sum of a row is 5D+r_i. This table is unchanged on reversing the edge.
    assert sum(r) == sum(s) == 3*D
    assert all((4*D+a+b) % 3 == 0 for a in r for b in s)
    return [[(4*D+a+b)//3 for b in s] for a in r]


def mixed(r, s, R, S, delta):
    """Pivot first in each list. The other two positions keep their order."""
    p = r[0]
    assert s[0] == R[0] == S[0] == p
    assert all(sum(v) == 3*D for v in (r, s, R, S))
    u = [2*D+p+r[i]+R[i] for i in J]
    v = [2*D+p+s[i]+S[i] for i in J]
    K = [[2*D+2*p, S[2], S[1]], [R[2], 0, 0], [R[1], 0, 0]]
    for i, j in product((1, 2), repeat=2):
        t = u[i]+v[j]-5*D
        assert not t % 2
        K[i][j] = t//2+(delta if i == j else -delta)
    return K


def interface(r, s, K, swapped=False):
    A, B = ([3, 1, 2], [0, 4, 5]) if swapped else ([0, 1, 2], [3, 4, 5])
    rows = Counter({(): 3*D})
    for L, z in ((A, r), (B, s)):
        for i in J:
            rows[tuple(sorted(L[j] for j in J if i != j))] += z[i]
    for i, j in product(J, repeat=2):
        rows[tuple(sorted((A[i], B[j])))] += K[i][j]
    assert sum(rows.values()) == N and min(rows.values()) >= 0
    assert all(sum(c for pair, c in rows.items() if j in pair) == 8*D for j in range(6))
    return rows


def options(left, right, flag):
    # Entries are p, far nonpivot weights R1,S1 and the signed adjustment.
    for i, j in product((LOW, HIGH), repeat=2):
        if left and right:
            d = D//4 if i != j else 0
            if flag:
                yield LOW, i, j, d
                yield D, min(i, 3*D//2), min(j, 3*D//2), 0
            else:
                yield LOW, i, j, 0
                if d:
                    yield LOW, i, j, -d
        else:
            yield LOW, i, j, 0
    # At least one far triple has coincident pivots. The other one may
    # have weight D on its other pivot through a different incident edge.
    yield LOW, MID, MID, 0
    for z in (LOW, D, 3*D//2, HIGH):
        yield LOW, z, MID, 0
        yield LOW, MID, z, 0


def cases():
    # Enumerate the change bits u. With three mixed directions, triangle
    # symmetry leaves just the number of changed triples. With fewer, take
    # all eight patterns and rotate the mixed directions into the prefix.
    for count in range(4):
        bits = product((0, 1), repeat=3) if count < 3 else (
            (1,)*k+(0,)*(3-k) for k in range(4))
        for u in bits:
            flag = count == 3 and sum(u) == 2
            choices = [tuple(options(u[i], u[(i+1) % 3], flag))
                       if i < count else ((LOW, 0, 0, 0),) for i in J]
            for z in product(*choices):
                p = [k[0] for k in z]
                # Within group i the pivot for edge i is 0. That for
                # edge i-1 is u_i, with arbitrary dummy pivots at leaves.
                weights = [(p[i], p[i-1], 3*D-p[i]-p[i-1]) if u[i]
                           else (LOW, MID, MID) for i in J]
                edges = []
                for i in J:
                    j = (i+1) % 3
                    r = weights[i]
                    if i >= count:
                        edges.append(neutral(r, weights[j]))
                        continue
                    h, a, b, d = z[i]
                    perm = (u[j], 1-u[j], 2)
                    s = tuple(weights[j][k] for k in perm)
                    R = (h, a, 3*D-h-a)
                    S = (h, b, 3*D-h-b)
                    K = mixed(r, s, R, S, d)
                    L = mixed(R, S, r, s, d)
                    yield_edge = (r, s, R, S, d)
                    if yield_edge not in checked:
                        assert interface(r, s, K) == interface(R, S, L, True)
                        checked.add(yield_edge)
                    edges.append([[row[k] for k in perm] for row in K])
                for i in J:
                    assert [sum(line) for line in edges[i]] == [5*D+x for x in weights[i]]
                yield count, u, z, edges


checked = set()


def run():
    cnt = Counter()
    nonzero = 0
    for count, u, z, edges in cases():
        try:
            T = tensor(edges)
        except AssertionError:
            print(count, u, z, edges)
            raise
        nonzero += sum(v > 0 for v in T.values())
        cnt[count] += 1
    print("Cases by mixed directions", dict(cnt), "total", sum(cnt.values()),
          "interface checks", len(checked), "positive triple counts", nonzero,
          "common denominator", N)


if __name__ == "__main__":
    run()
