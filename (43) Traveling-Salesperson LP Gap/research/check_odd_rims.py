"""Exact local inequality in odd-rims.md, using only the standard library.

The finite part of the proof concerns one contact law on a nine-cycle.
There is no enumeration of TSP points, quotients, or numbers of rims.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product


def labels(n):
    # (k,i) is the contact pair from i clockwise to i+k, k the shorter distance.
    return tuple((k, i) for k in range(n // 2 + 1) for i in range(n))


def index(a, b, n):
    if (b - a) % n > n // 2:
        a, b = b, a
    return (b - a) % n * n + a % n


def atoms(n):
    @lru_cache(None)
    def cover(vertices):
        if not vertices:
            return [()]
        a, *others = vertices
        ans = []
        for size in [1, 2] + list(range(3, len(vertices) + 1, 2)):
            for subset in combinations(others, size - 1):
                rest = cover(tuple(v for v in others if v not in subset))
                for order in permutations(subset):
                    if order and order[0] > order[-1]:
                        continue
                    path = (a,) + order + (a,)
                    cycle = tuple(index(x, y, n) for x, y in zip(path, path[1:]))
                    ans.extend(cycle + suffix for suffix in rest)
        return ans

    return cover(tuple(range(n)))


def canonical(A, n):
    pairs = [labels(n)[x] for x in A]
    return min(tuple(sorted(index(r + s * i, r + s * (i + k), n)
                            for k, i in pairs))
               for r in range(n) for s in (1, -1))


def portion(F, start, length):
    hits = sum(F[(start + i) % len(F)] for i in range(length))
    return hits - 2 * int(hits > 0)


def default_costs(F):
    """Scaled by 180, with the split bonus handled separately."""
    n = len(F)
    basic = tuple(180 * portion(F, i, k) for k, i in labels(n))
    relevant = {}
    if n == 9:
        for i in range(n):
            hits = [t for t in range(4) if F[(i + t) % n]]
            relevant[i] = ([(i + t) % n for t in range(min(hits) + 1, max(hits) + 1)]
                           if hits else [])
    return basic, relevant


def bonus(A, relevant):
    long = [x % 9 for x in A if x >= 36]
    M = Counter((i + t) % 9 for i in long for t in (1, 2, 3))
    assert all(m <= 6 for m in M.values())
    # 2 * 180 / (6 max(3,M)) is always integral.
    return sum(60 // max(3, M[j]) for i in long for j in relevant[i])


def exceptions(n):
    out = set()
    laws = atoms(n)
    rows = 0
    for F in product((0, 1), repeat=n):
        if F != max(G[t:] + G[:t] for G in (F, F[::-1]) for t in range(n)):
            continue
        rows += 1
        c, relevant = default_costs(F)
        rhs = (n - 4) * 60 * sum(F)
        for A in laws:
            excess = sum(c[x] for x in A) - rhs
            if excess > 0 and (n == 7 or excess > bonus(A, relevant)):
                out.add(canonical(A, n))
    print(n, "contacts,", len(laws), "atoms,", rows,
          "subset orbits,", len(out), "exceptional atom orbits")
    return out


# Each key is the sorted list of pairs written as two digits ki.
# Start with six short unsplit arcs for each occurrence in the key.
# A change (ki,rev,j,count) replaces count of those arcs by arcs in direction
# rev (0 short, 1 long), split at contact j (-1 for no split).
PLANS = {
    "00 31 31 32 32 33 33": [(31, 1, -1, 6)],
    "00 01 05 42 42 43 43 44 44": [(42, 1, -1, 4), (43, 1, -1, 2)],
    "00 14 14 46 46 47 47 48 48": [(46, 1, -1, 4), (47, 1, -1, 2)],
    "00 41 41 42 42 43 43 44 44": [
        (41, 0, 3, 1), (41, 0, 4, 1), (41, 1, -1, 4),
        (42, 0, 5, 1), (42, 1, 8, 1), (43, 0, 6, 1), (43, 1, 0, 1),
        (44, 0, 7, 1), (44, 1, -1, 3), (44, 1, 2, 1)],
    "10 31 35 42 42 43 43 44 45": [
        (43, 0, 4, 1), (44, 0, 5, 1), (44, 1, -1, 4)],
    "10 32 42 43 43 44 44 45 46": [
        (42, 1, 8, 1), (43, 0, 6, 1), (44, 1, -1, 4), (45, 1, -1, 5)],
    "10 41 42 42 43 43 44 44 45": [
        (42, 0, 3, 1), (42, 0, 4, 1), (42, 0, 5, 1), (43, 1, -1, 1),
        (43, 1, 8, 1), (43, 1, 1, 1), (43, 1, 2, 1),
        (44, 0, 6, 1), (45, 0, 7, 1)],
    "20 32 43 43 44 44 45 46 46": [
        (32, 0, 4, 1), (44, 1, 1, 1), (45, 1, -1, 3)],
    "20 41 42 43 43 44 44 45 46": [
        (43, 0, 6, 1), (43, 1, 0, 1), (44, 1, -1, 1),
        (44, 1, 3, 1), (45, 1, 4, 1), (46, 0, 7, 1)],
}


def verify_changes(A, changes, n):
    weights = Counter(A)
    arcs = Counter({(q, 0, -1): 6 * w for q, w in weights.items()})
    for ki, rev, j, count in changes:
        k, i = divmod(ki, 10)
        q = k * n + i
        assert q in weights and rev in (0, 1) and count > 0
        arcs[q, 0, -1] -= count
        arcs[q, rev, j] += count
    requests = Counter()
    splits = Counter()
    parts = Counter()
    assert sum(arcs.values()) == 6 * n
    for (q, rev, j), w in arcs.items():
        assert w >= 0
        k, i = labels(n)[q]
        b, length = ((i + k) % n, n - k) if rev else (i, k)
        if j != -1:
            assert 0 <= j < n and 0 < (j - b) % n < length
            requests[j] += w
            splits[q] += w
            parts[b, (j - b) % n] += w
            parts[j, length - (j - b) % n] += w
        else:
            parts[b, length] += w
    assert all(w <= 1 for w in requests.values())
    assert all(4 * w <= 6 * weights[q] for q, w in splits.items())
    for F in product((0, 1), repeat=n):
        value = sum(w * portion(F, i, k) for (i, k), w in parts.items())
        assert value <= 2 * (n - 4) * sum(F), (A, F, value)
    return 1 << n


def main():
    tested = 0
    for n in (7, 9):
        bad = exceptions(n)
        table = {}
        for key, plan in PLANS.items():
            if len(key.split()) == n:
                A = tuple(int(q[0]) * n + int(q[1]) for q in key.split())
                assert A == canonical(A, n)
                table[A] = plan
        assert set(table) == bad, (bad - table.keys(), table.keys() - bad)
        for A, plan in table.items():
            tested += verify_changes(A, plan, n)
    print("Passed", tested, "exceptional plan inequalities.")


if __name__ == "__main__":
    main()
