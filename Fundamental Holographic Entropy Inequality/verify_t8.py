#!/usr/bin/env python3
"""Self-contained exact T8 verification. Run with Python 3.11 or later.
The only input files are certificates/T8.bits.gz and certificates/T8_tight.json.
No code from the search, a SAT solver, or a numerical library is imported.
"""
from itertools import combinations
from pathlib import Path
from collections import deque
from math import gcd
import gzip
import json
import sys
import time

ROOT = Path(__file__).resolve().parent / "certificates"
PARTIES = "ABCDEFGHO"
REGIONS = ["".join(s) for k in range(1, 9)
           for s in combinations(PARTIES[:-1], k)]
LEFT = """ABC 2ADE 2AFG CDG CEF 2CEG ABCH ABEG ACDG ACEF BDFH BDGH
BEFG 2BEFH 2BEGH CDFH CEGH 2DEFG 2ABDFH ABEGH ACDGH ACEFH BCDEF
BCDEG 3BCDFG 3BCEFG BCFGH"""
RIGHT = """B 3C 2E 3G AB 2AD 2AF BH CD CE CH 2DF 2DG 2EF EG FH ABH
BDH BEF BEG BEH EGH 3ACEG 3BCFG ABDGH ABEFH ACDFH BEFGH 4BCDEFG
BCDFGH BCEFGH 2ABCDEFGH"""
WORDS = """0111 0210 0021 0102 0120 0012 0201 2110 2011 2101
2210 2021 2102 2120 2012 2201 0122 0212 0221"""


def check(ok, message):
    if not ok:
        raise ValueError(message)


def parse(line):
    terms = [(w[1:], int(w[0])) if w[0].isdigit() else (w, 1)
             for w in line.split()]
    check([s for s, _ in terms] == [s for s in REGIONS if s in dict(terms)],
          "support order")
    return terms


L, R = parse(LEFT), parse(RIGHT)
Q = [dict(L).get(s, 0) - dict(R).get(s, 0) for s in REGIONS]


def pin(terms, party, k):
    """k=0 gives one bit per support. k>0 gives k times the unit expansion."""
    pos = value = 0
    for s, weight in terms:
        length = k * weight if k else 1
        if party in s:
            value |= ((1 << length) - 1) << pos
        pos += length
    return value


PINS = [pin(L, t, 0) for t in PARTIES]


def conflicts():
    """Masks of incompatible earlier choices when setting each left bit.
    A pair of left bits is compatible iff some terminal realizes both.
    """
    rules = []
    for j in range(len(L)):
        one, zero = [0, 0], [0, 0]
        for b in range(2):
            for i in range(j):
                sides = {(p >> i) & 1 for p in PINS if (p >> j) & 1 == b}
                if 1 not in sides:
                    zero[b] |= 1 << i
                if 0 not in sides:
                    one[b] |= 1 << i
        rules.append((one, zero))
    return rules


RULES = conflicts()


def legal(x):
    for i, (one, zero) in enumerate(RULES):
        b = (x >> i) & 1
        if (x & zero[b]) or (~x & one[b]):
            return False
    return 0 <= x < (1 << len(L))


def enumerate_words(equal_only=False):
    # Start with the empty prescription. At every stage keep all and only
    # the compatible assignments of the first j bits. Sort once at the end.
    words = [0]
    for j, (one, zero) in enumerate(RULES):
        mask = ((1 << j) - 1) if not equal_only else sum(
            1 << i for i in range(j) if L[i][1] == L[j][1])
        new = []
        for b in (0, 1):
            require, forbid = one[b] & mask, zero[b] & mask
            new.extend(x | (b << j) for x in words if not (x & forbid) and
                       (x & require) == require)
        words = new
    return sorted(words)


def positive(equal_only=False):
    steps = [2 * a for _, a in L]
    name = "T8_full" if equal_only else "T8"
    with gzip.open(ROOT / (name + ".bits.gz"), "rb") as f:
        meta = json.loads(f.readline())
        check(meta == dict(vector=Q, k=2, steps=steps,
                           groups=steps if equal_only else [0] * len(L),
                           format="bits-le"), "map header")
        raw = f.read()
    width = sum(2 * w for _, w in R)
    size = (width + 7) // 8
    words = enumerate_words(equal_only)
    check(len(raw) == len(words) * size, "map length")
    # Numerical order on left support masks agrees with the mixed-radix
    # order since each support is either empty or full.
    table = {}
    edges = 0
    for i, x in enumerate(words):
        y = int.from_bytes(raw[i * size:(i + 1) * size], "little")
        check(y.bit_length() <= width, "stray output bit")
        a = x
        while a:
            bit = a & -a
            a -= bit
            z = table.get(x ^ bit)
            if z is not None:
                check((z ^ y).bit_count() <= steps[bit.bit_length() - 1],
                      "map edge")
                edges += 1
        table[x] = y
    for t, p in zip(PARTIES, PINS, strict=True):
        check(table[p] == pin(R, t, 2), "map pin " + t)
    counts = (len(table), edges, len(set(table.values())), width)
    if not equal_only:
        check(counts == (820608, 6863104, 37904, 100), "map inventory")
    print(name, "map verified (inputs, edges, images, bits)", counts, flush=True)


def obstruction():
    """Direct Boolean test. Keep all right copies independent, even identical
    ones. No folding, order assumption, output sorting or equivariance.
    """
    left = [s for s, _ in L]
    stars = [("ABDFH",), ("ABEGH", "ABEG"), ("ACDGH", "ACDG"),
             ("ACEFH", "ACEF")]
    def word(c):
        check(c[0] in "02" and all(a in "012" for a in c), "levels")
        chosen = [s for names, a in zip(stars, c, strict=True)
                  for s in names[:int(a)]]
        x = sum(1 << left.index(s) for s in chosen)
        check(legal(x), "incompatible obstruction word")
        return sum(1 << j for j, s in enumerate(
                   [S for S, w in L for _ in range(w)]) if s in chosen)
    X = list(map(word, WORDS.split()))
    check(len(set(X)) == len(X) == 19, "obstruction size")
    A = [pin(L, t, 1) for t in PARTIES]
    B = [pin(R, t, 1) for t in PARTIES]
    for i, j in combinations(range(9), 2):
        check((A[i] ^ A[j]).bit_count() == (B[i] ^ B[j]).bit_count(),
              "terminal distances")
    # The word lies between O and A on a geodesic. Equality of the pin
    # distances forces its image into this very same interval on the right.
    check(A[0].bit_count() == B[0].bit_count() == 14 and
          A[-1] == B[-1] == 0 and all(not (x & ~A[0]) for x in X),
          "interval reduction")
    # List the entire 14-dimensional interval of the 50-bit output cube.
    candidates = [[] for _ in range(15)]
    y = B[0]
    while True:
        candidates[y.bit_count()].append(y)
        if not y:
            break
        y = (y - 1) & B[0]
    domains = []
    for x in X:
        limits = [(x ^ a).bit_count() for a in A]
        domains.append([y for y in candidates[x.bit_count()]
                        if all((y ^ b).bit_count() <= r
                               for b, r in zip(B, limits, strict=True))])
    # For each ordered pair and each label in the first domain, store
    # the exact set of supporting labels in the second. No path shortcut.
    N = len(X)
    support = [[] for _ in X]
    for i in range(N):
        for j in range(N):
            if i == j:
                continue
            limit = (X[i] ^ X[j]).bit_count()
            rows = [sum(1 << t for t, z in enumerate(domains[j])
                        if (y ^ z).bit_count() <= limit)
                    for y in domains[i]]
            support[j].append((i, rows))
    visited = 0
    def feasible(d, queue):
        nonlocal visited
        visited += 1
        if 0 in d:
            return False
        while queue:
            j = queue.popleft()
            for i, rows in support[j]:
                old = curr = d[i]
                while curr:
                    bit = curr & -curr
                    curr -= bit
                    if not (rows[bit.bit_length() - 1] & d[j]):
                        d[i] -= bit
                if not d[i]:
                    return False
                if d[i] != old:
                    queue.append(i)
        choices = [(w.bit_count(), i) for i, w in enumerate(d)
                   if w.bit_count() > 1]
        if not choices:
            return True
        i = min(choices)[1]
        w = d[i]
        while w:
            branch = d.copy()
            branch[i] = w & -w
            w -= branch[i]
            if feasible(branch, deque([i])):
                return True
        return False
    check(not feasible([(1 << len(d)) - 1 for d in domains],
                       deque(range(N))), "a local assignment exists")
    print("No unit-output assignment on 19 realizable words, 171 pairs.",
          "Search nodes", visited, "largest domain", max(map(len, domains)),
          flush=True)


def entropies(graph):
    """Edmonds-Karp with distinct terminals joined to a new source/sink."""
    n, edges = graph["vertices"], graph["edges"]
    check(type(n) is int and 9 <= n <= 50, "vertex count")
    s, t = n, n + 1
    base = [{} for _ in range(n + 2)]
    inf = 1
    for i, j, w in edges:
        check(all(type(a) is int for a in (i, j, w)) and
              0 <= i < n and 0 <= j < n and i != j and w >= 0,
              "edge or capacity")
        base[i][j] = base[i].get(j, 0) + w
        base[j][i] = base[j].get(i, 0) + w
        inf += w
    values = []
    for region in REGIONS:
        res = [d.copy() for d in base]
        for i, name in enumerate(PARTIES):
            j = s if name in region else t
            res[i][j] = res[j][i] = inf
        value = 0
        while True:
            seen = {s: None}
            todo = [s]
            for u in todo:
                for v, w in res[u].items():
                    if w and v not in seen:
                        todo.append(v)
                        seen[v] = u
                if t in seen:
                    break
            if t not in seen:
                break
            a, v = inf, t
            while v != s:
                u = seen[v]
                a = min(a, res[u][v])
                v = u
            v = t
            while v != s:
                u = seen[v]
                res[u][v] -= a
                res[v][u] += a
                v = u
            value += a
        check(all((i in seen) == (name in region)
                  for i, name in enumerate(PARTIES)), "terminal shores")
        cut = sum(w for i, j, w in edges if (i in seen) != (j in seen))
        check(value == cut, "max flow and cut disagree")
        values.append(value)
    return values


def determinant(matrix):
    """Fraction-free Gaussian elimination with checked exact divisions."""
    n = len(matrix)
    check(all(len(row) == n for row in matrix), "minor shape")
    sign = prev = 1
    for j in range(n - 1):
        i = next((i for i in range(j, n) if matrix[i][j]), None)
        if i is None:
            return 0
        if i != j:
            sign = -sign
            matrix[i], matrix[j] = matrix[j], matrix[i]
        pivot = matrix[j]
        for row in matrix[j + 1:]:
            x = row[j]
            for k in range(j + 1, n):
                a, rem = divmod(pivot[j] * row[k] - x * pivot[k], prev)
                check(rem == 0, "non-integral elimination")
                row[k] = a
            row[j] = 0
        prev = pivot[j]
    return sign * matrix[-1][-1]


def rank():
    pack = json.loads((ROOT / "T8_tight.json").read_bytes())
    check(pack["q"] == Q and pack["parties"] == 8 and
          len(pack["graphs"]) == 254, "graph metadata")
    def evaluate(row):
        return sum(a * b for a, b in zip(Q, row, strict=True))
    matrix = list(map(entropies, pack["graphs"]))
    check(all(evaluate(row) == 0 for row in matrix), "nonzero gap")
    # The star on ABCE supplies the 255th direction.
    star = dict(vertices=10, edges=[[i, 9, 1] for i in (0, 1, 2, 4)])
    check(evaluate(entropies(star)) == 4, "strict direction")
    det = determinant([row[:-1] for row in matrix])
    check(det == 9 * 2**270, "unexpected determinant")
    print("254 tight graphs. Unit star on ABCE has slack 4.", flush=True)
    print("Minor omitting ABCDEFGH, signed determinant", det, flush=True)
    print("This is 9 times 2^270.", flush=True)


if __name__ == "__main__":
    check(len(Q) == 255 and gcd(*Q) == 1 and len(L) == 27 and len(R) == 32
          and sum(a for _, a in L) == 38 and sum(a for _, a in R) == 50
          and not (dict(L).keys() & dict(R).keys()), "normal")
    tests = {"obstruction": obstruction, "map": positive, "rank": rank}
    start = time.monotonic()
    for test in sys.argv[1:] or list(tests):
        tests[test]()
        print("Passed", test, "elapsed", round(time.monotonic() - start, 2),
              "seconds", flush=True)
