"""Standalone rational PEP checker. Use unscaled f and ordinary gradients.

Only the Python standard library is imported. Rebuild the complete residual
Gram coefficient matrix from the raw THG inequalities, clear denominators,
check an exact null vector and test positive definiteness on its complement.
No root finding, candidate-generation code or solver is used during replay.
"""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import json
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read_problem(record):
    n, h, k = record['n'], Q(record['h']), Q(record['kappa'])
    require(isinstance(n, int) and n >= 1 and 0 < h <= 2 and 0 <= k < 1, 'domain')
    p = 1-k*h
    slow = p**n / (1 + h*(1-k)*sum(p**i for i in range(n)))
    fast = abs(1-h)**n
    d = 1/max(fast, slow)
    require(d == Q(record['d']), 'wrong target')
    label = 'tie' if slow == fast else ('slow' if slow > fast else 'fast')
    require(record['branch'] == label, 'wrong branch')
    lam = {(i, j): Q(w) for i, j, w in record['weights']}
    require(len(lam) == len(record['weights']), 'duplicate weight')
    m = n+2
    require(all(0 <= i < m and 0 <= j < m and i != j and w > 0
                for (i, j), w in lam.items()), 'invalid weight')
    flow = [Q(0)]*m
    for (i, j), w in lam.items():
        flow[i] += w
        flow[j] -= w
    require(all(s == 0 for s in flow), 'uncancelled function coefficient')
    return n, h, k, d, lam, (slow > fast)


def direct_example(n, h, k, d, slow):
    """A fresh objective evaluation, including its values and directed slacks."""
    x, tau = Q(1), 1/d
    triples = []
    for _ in range(n+1):
        if slow and abs(x) > tau:
            f = x*x/2 - (1-k)*(abs(x)-tau)**2/2
            g = x - (1-k)*(x-(tau if x > 0 else -tau))
        else:
            f, g = x*x/2, x
        triples.append((x, f, g))
        x -= h*g
    require(abs(triples[-1][2])*d == 1, 'example fails to attain the proposed value')
    v = [Q(1)] + [g for x, f, g in triples]
    triples.append((Q(0), Q(0), Q(0)))
    for x, f, g in triples:
        for y, a, u in triples:
            dx, dg = x-y, g-u
            q = 2*(f-a-u*dx) - k*dx*dx - (dg-k*dx)**2/(1-k)
            require(q >= 0, 'infeasible direct example')
    return v


def integer_residual(n, h, k, d, lam):
    """Return a positive multiple of R-d²O-sum(lambda_ij M_ij).

    In the physical basis (x0, grad_0, ..., grad_n), the raw slack is
    2(f_i-f_j) - 2<grad_j,dx> - ||dg||² - k/(1-k)||dx-dg||².
    All matrix arithmetic below uses Python integers.
    """
    m = n+2
    den = h.denominator
    cn = k.numerator
    cd = k.denominator - cn
    common = lcm((d*d).denominator, *(v.denominator for v in lam.values()))
    eye = [[int(i == j)*den for j in range(m)] for i in range(m)]
    zero = [0]*m
    x = [eye[0].copy()]
    for i in range(n):
        row = x[-1].copy()
        row[i+1] -= h.numerator
        x.append(row)
    x.append(zero)
    g = eye[1:]+[zero]
    A = [[0]*m for _ in range(m)]
    A[0][0] = cd*den**2*common
    A[-1][-1] = -cd*den**2*int(common*(d*d))

    def outer(c, a, b):
        for i, ai in enumerate(a):
            if ai and c:
                v = ai*c
                row = A[i]
                for j, bj in enumerate(b):
                    if bj:
                        row[j] += v*bj

    for (i, j), value in lam.items():
        w = int(common*value)
        dx = [a-b for a, b in zip(x[i], x[j])]
        dg = [a-b for a, b in zip(g[i], g[j])]
        diff = [a-b for a, b in zip(dx, dg)]
        outer(cd*w, g[j], dx)
        outer(cd*w, dx, g[j])
        outer(cd*w, dg, dg)
        outer(cn*w, diff, diff)
    return A


def positive_minors(A):
    """Sylvester's criterion via symmetric fraction-free Bareiss elimination.

    After eliminating i rows the next pivot equals the leading minor of
    order i+1. Every division must be exact. No square roots or thresholds.
    """
    m, prev, bits = len(A), 1, []
    for i in range(m):
        pivot = A[i][i]
        require(pivot > 0, f'leading minor {i+1} not positive')
        bits.append(pivot.bit_length())
        for j in range(i+1, m):
            for k in range(j, m):
                value, rem = divmod(pivot*A[j][k]-A[i][j]*A[i][k], prev)
                require(rem == 0, 'nonexact Bareiss division')
                A[j][k] = value
        prev = pivot
    return bits


def verify(record):
    n, h, k, d, lam, slow = read_problem(record)
    v = direct_example(n, h, k, d, slow)
    A = integer_residual(n, h, k, d, lam)
    require(all(row[i] == A[i][j] for j, row in enumerate(A)
                for i in range(n+2)), 'nonsymmetric')
    c = lcm(*(u.denominator for u in v))
    y = [int(u*c) for u in v]
    require(y[0] == c > 0, 'invalid null vector')
    require(all(sum(i*j for i, j in zip(row, y)) == 0 for row in A), 'kernel')
    if record['branch'] == 'tie' or (h == 2 and k == 0):
        # The residual here is a positive multiple of ||x_n-grad_n||².
        # Check its rank-one factorization exactly, including every entry.
        u = [h.denominator]+[-h.numerator]*n+[-h.denominator]
        require(A[0][0] > 0 and all(A[i][j]*u[0]**2 == A[0][0]*u[i]*u[j]
                for i in range(n+2) for j in range(n+2)), 'rank-one slack')
        if record['branch'] == 'tie':
            direct_example(n, h, k, d, True)
        return dict(n=n, weights=len(lam), rank=1, branch=record['branch'],
                    positive_leading_minors=1, largest_minor_bits=A[0][0].bit_length())
    # Split any vector into a multiple of y and one with first coordinate 0.
    # The first term contributes nothing. Check the form on the latter subspace.
    bits = positive_minors([row[1:] for row in A[1:]])
    return dict(n=n, weights=len(lam), rank=n+1, branch=record['branch'],
                positive_leading_minors=len(bits), largest_minor_bits=max(bits))


if __name__ == '__main__':
    files = sys.argv[1:] or sorted(Path('results/rational').glob('*.json'))
    require(bool(files), 'no certificates')
    for path in files:
        item = json.loads(Path(path).read_text(encoding='utf-8'))
        print(Path(path).stem, verify(item), flush=True)
    print(len(files), 'rational certificates passed')
