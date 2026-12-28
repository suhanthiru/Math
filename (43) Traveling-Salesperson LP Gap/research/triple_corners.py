"""Vertices of the triple-weight regions for a fixed list of mixed directions."""
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction as F


# The normalized weights z = 4*x - 1 are measured in sixths at breakpoints.
KNOTS = (0, 2, 3, 4, 6)


def det(rows):
    if not rows:
        return 1
    return sum((1-2*(i % 2))*a*det([row[:i] + row[i+1:] for row in rows[1:]])
               for i, a in enumerate(rows[0]) if a)


def bases(A):
    # List all maximal independent column sets. For each, select one row basis.
    m, n = len(A), len(A[0])
    for r in range(min(m, n), 0, -1):
        found = False
        for col in combinations(range(n), r):
            for row in combinations(range(m), r):
                B = [[A[i][j] for j in col] for i in row]
                d = det(B)
                if d:
                    inv = [[(-1)**(i+j)*det([a[:j] + a[j+1:] for a in B[:i] + B[i+1:]])
                            for i in range(r)] for j in range(r)]
                    yield row, col, inv, d
                    found = True
                    break
        if found:
            return


def glue(m, u, equal):
    n = len(u)
    a = list(range(3*n))

    def join(i, j):
        x, y = a[i], a[j]
        a[:] = [x if t == y else t for t in a]

    for i in range(m):
        j = (i+1) % n
        join(3*i, 3*j+u[j])
        if equal[i]:
            join(3*i+1, 3*j+(1-u[j] if equal[i] == 1 else 2))
    ids = tuple(dict.fromkeys(a))
    return tuple(ids.index(x) for x in a)


@lru_cache(None)
def corners(ids):
    n = 1+max(ids)
    A = [tuple(ids[i:i+3].count(j) for j in range(n)) for i in range(0, len(ids), 3)]
    points = set()
    for row, col, inv, d in bases(A):
        fixed = [j for j in range(n) if j not in col]
        assert len(fixed) <= 4
        for vals in product(KNOTS, repeat=len(fixed)):
            x = [0]*n
            for j, v in zip(fixed, vals):
                x[j] = v*d
            rhs = [6-sum(A[i][j]*v for j, v in zip(fixed, vals)) for i in row]
            for j, a in zip(col, inv):
                x[j] = sum(w*v for w, v in zip(a, rhs))
            if any(v*d < 0 for v in x) or any(sum(v*w for v, w in zip(x, a)) != 6*d for a in A):
                continue
            points.add(tuple(F(x[i], 6*d) for i in ids))
    return points


def allpoints(m, u):
    out = set()
    for equal in product(range(3), repeat=m):
        out.update(corners(glue(m, u, equal)))
    return out
