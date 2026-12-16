"""Independent all-field audit of the Laderman pair-span restriction.

Python 3.10+, standard library only. Run python search/universal.py.
All matrix operations are over the integers, with pivots only at +1 or -1.
No primality, modular sampling, numerical ranks or rational inverses are used.
"""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
INDICES = range(23)


def require(condition):
    if not condition:
        raise ArithmeticError("all-field verification failed")


def sparse(entries):
    return {i: v for i, v in enumerate(entries) if v}


def subtract(target, coefficient, source):
    for i, value in source.items():
        z = target.get(i, 0) - coefficient * value
        if z:
            target[i] = z
        else:
            target.pop(i, None)


def eliminate(columns, stop=None):
    """Return rank and a kernel basis, or the requested rank lower bound.

    Each new column is cleared against the earlier pivots in creation order.
    The pivot rows on the independent columns form a triangular matrix with
    diagonal entries +/-1 after these column operations. A dependent column
    yields a relation with its own coefficient 1 and no other dependent
    column in its support. Both conclusions survive every base change.
    """
    pivots = {}
    relations = []
    for j, column in enumerate(columns):
        reduced, relation = column.copy(), {j: 1}
        while overlap := pivots.keys() & reduced.keys():
            i = min(overlap, key=lambda k: pivots[k][0])
            _, prev, coeffs = pivots[i]
            z = reduced[i] * prev[i]  # inverse of a sign is itself
            subtract(reduced, z, prev)
            subtract(relation, z, coeffs)
        if reduced:
            choices = [i for i, x in reduced.items() if abs(x) == 1]
            require(choices)
            pivots[max(choices)] = len(pivots), reduced, relation
            if len(pivots) == stop:
                return stop, None
        else:
            relations.append(relation)
    return len(pivots), relations


def wedge(vectors):
    """Accumulate alternating products, indexing a basis blade by a bit mask."""
    result = {0: 1}
    for vector in vectors:
        new = Counter()
        for i, y in sparse(vector).items():
            for mask, x in result.items():
                if mask & (1 << i):
                    continue
                sign = (-1) ** (mask >> i).bit_count()
                new[mask | (1 << i)] += sign * x * y
        result = {s: t for s, t in new.items() if t}
    return result


def minor_column(a, b, indices):
    left = wedge(a[i] for i in indices)
    right = wedge(b[i] for i in indices)
    return {(i, j): x * y for i, x in left.items() for j, y in right.items()}


def forbidden_graph(a, b):
    for r, expected in enumerate((23, 253, 1667), start=1):
        sets = list(combinations(INDICES, r))
        rank, relations = eliminate(minor_column(a, b, h) for h in sets)
        require(rank == expected and len(relations) == len(sets) - rank)
    # Here r = 3. A sign on a kernel vector ensures this coordinate survives
    # even in characteristic two. No extra forbidden triples can appear.
    active = {sets[j] for v in relations for j in v}
    units = {sets[j] for v in relations for j, x in v.items() if abs(x) == 1}
    require(active == units and len(sets) - len(active) == 1531)
    edges = set(combinations(INDICES, 2))
    for h in active:
        edges.difference_update(combinations(h, 2))
    require(len(edges) == 133)
    return edges


def check_matchings(edges, rank):
    neighbors = [set() for _ in INDICES]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    # Breadth-first enumeration by size. The degree test is hereditary.
    survivors, visited = Counter(), Counter()
    level = {frozenset()}
    while level:
        next_level = set()
        for h in level:
            if h:
                visited[len(h)] += 1
                d = rank(h)
                if d <= len(h) - 2:
                    require(d == len(h) - 2)
                    require(any(i in h and j in h and rank(h - {i, j}) == d
                                for i, j in edges))
                    survivors[len(h)] += 1
            for j in INDICES:
                if j in h:
                    continue
                larger = h.union([j])
                if all(len(neighbors[v] & larger) <= 1 for v in larger):
                    next_level.add(larger)
        level = next_level
    require(visited == Counter(dict(enumerate(
        (23, 253, 692, 1082, 1012, 676, 256, 46, 2), start=1))))
    require(survivors == Counter({5: 4, 6: 12, 7: 12, 8: 4}))


def action(row, a, b, w):
    """u (a b^T tensor skew(w)) via a contraction and a 3D cross product."""
    x, y, z = [sum(row[3*i+j] * a[i] for i in range(9)) for j in range(3)]
    p, q, r = w
    return [v*t for v in b for t in (z*q-y*r, x*r-z*p, y*p-x*q)]


def dot(row, column):
    return sum(row[i] * x for i, x in column.items())


def check_koszul(a, b, c, record):
    h, coords, rows = record["H"], record["coords"], record["rows"]
    require(len(coords) == len(set(coords)) == 3 and set(coords) <= set(range(9)))
    require(len(rows) == 11 and all(len(u) == 27 and all(type(z) is int for z in u)
                                  for u in rows))
    constraints = []
    for u in rows:
        fixed = [0] * 27
        for i in INDICES:
            if i in h:
                f = action(u, a[i], b[i], [c[i][j] for j in coords])
                fixed = [x + y for x, y in zip(fixed, f)]
            else:
                for unit in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
                    d = action(u, a[i], b[i], unit)
                    if any(d):
                        constraints.append(d)
        # Find a dual column v. Check its integer pairings directly.
        _, duals = eliminate(sparse(col) for col in zip(*constraints))
        if not constraints:
            duals = [{i: 1} for i in range(27)]
        require(any(abs(dot(fixed, v)) == 1 and
                    all(dot(r, v) == 0 for r in constraints) for v in duals))
        constraints.append(fixed)


def audit(mode, terms, records):
    a, b, c = [[t[(mode + j) % 3] for t in terms] for j in range(3)]

    def rank(h, stop=None):
        return eliminate((sparse(c[i]) for i in sorted(h)), stop)[0]

    edges = forbidden_graph(a, b)
    check_matchings(edges, rank)
    # Here we only need min(rank, 4). This avoids assumptions about ranks
    # above four, which may depend on the characteristic.
    minima = [min(rank(h, 4) for h in combinations(INDICES, n)) for n in range(1, 6)]
    require(minima == [1, 2, 2, 3, 3])
    sextuples = {h for h in combinations(INDICES, 6) if rank(h, 4) == 3}
    require(len(sextuples) == 4)
    require(all(rank((*h, i), 4) == 4
                for h in sextuples for i in INDICES if i not in h))
    for record in records:
        if record["mode"] == mode:
            sextuples.remove(tuple(record["H"]))
            check_koszul(a, b, c, record)
    require(not sextuples)
    print(("AB", "BC", "CA")[mode], "all fields: ranks 23,253,1667;"
          " 1531 forbidden triples; 133 edges; 32 matching cases eliminated;"
          " 4 sextuples; 44 unit Koszul pairings")


if __name__ == "__main__":
    terms = json.loads((HERE.parent / "laderman.json").read_text(encoding="utf-8-sig"))
    records = json.loads((HERE / "koszul.json").read_text(encoding="utf-8-sig"))
    require(len(records) == 12 and len(terms) == 23)
    require(all(len(t) == 3 and all(len(v) == 9 and all(type(z) is int for z in v)
                                    for v in t) for t in terms))
    for i, j, k in product(range(9), repeat=3):
        value = sum(a[i]*b[j]*c[k] for a, b, c in terms)
        require(value == int(i % 3 == j // 3 and i // 3 == k // 3 and j % 3 == k % 3))
    for mode in range(3):
        audit(mode, terms, records)
