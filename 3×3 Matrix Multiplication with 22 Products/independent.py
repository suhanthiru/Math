"""Independent rational check by evaluating bilinear algorithms on matrix units.

With no arguments, run the positive, negative and valuation controls.
With one filename, verify its identity and report the actual summand valuations.
Requires only Python 3.9+.
"""

import json
from copy import deepcopy
from fractions import Fraction
from math import inf, lcm
from pathlib import Path
import sys


def rationals(data):
    """Strict row-major JSON layout. Reject JSON decimals and Booleans."""
    if type(data) is not list:
        raise ValueError("expected a list of terms")
    terms = []
    for triple in data:
        if type(triple) is not list or len(triple) != 3:
            raise ValueError("expected a triple")
        term = []
        for row in triple:
            if type(row) is not list or len(row) != 9:
                raise ValueError("expected a list of length nine")
            if any(type(x) not in (int, str) for x in row):
                raise ValueError("expected integers or quoted rationals")
            term.append([Fraction(x) for x in row])
        terms.append(term)
    return terms


def clear_denominators(terms):
    """Produce an integer algorithm for D times the rational algorithm."""
    integral, denominators = [], []
    for term in terms:
        rows = []
        d = 1
        for row in term:
            m = lcm(*(q.denominator for q in row))
            rows.append([q.numerator * (m // q.denominator) for q in row])
            d *= m
        integral.append(rows)
        denominators.append(d)
    scale = lcm(*denominators)
    for term, d in zip(integral, denominators):
        term[2] = [w * (scale // d) for w in term[2]]
    return scale, integral


def dot(x, y):
    return sum(u * v for u, v in zip(x, y))


def bilinear(terms, x, y):
    out = [0] * 9
    for a, b, c in terms:
        u = dot(a, x) * dot(b, y)
        out = [v + u * w for v, w in zip(out, c)]
    return out


def ordinary(x, y):
    rows = [x[0:3], x[3:6], x[6:9]]
    columns = [y[0::3], y[1::3], y[2::3]]
    return [dot(row, col) for row in rows for col in columns]


def residuals(terms):
    scale, integral = clear_denominators(terms)
    units = [[0] * i + [1] + [0] * (8 - i) for i in range(9)]
    failures = {}
    for p, x in enumerate(units):
        for q, y in enumerate(units):
            out = bilinear(integral, x, y)
            expected = ordinary(x, y)
            for s in range(9):
                diff = out[s] - scale * expected[s]
                if diff:
                    failures[p, q, s] = Fraction(diff, scale)
    return failures


def v2(n):
    return (n & -n).bit_length() - 1 if n else inf


def factor_orders(term):
    return [min(v2(q.numerator) - v2(q.denominator) for q in row) for row in term]


def controls(data):
    def require(ok, name):
        if not ok:
            raise AssertionError(name)
        print("PASS", name)

    terms = rationals(data)
    require(len(terms) == 23 and not residuals(terms), "Laderman, 729 coefficients over Q")

    bad = deepcopy(terms)
    bad[22][0][8] += 1
    require(residuals(bad) == {(8, 8, 8): 1}, "M23 perturbation, exactly one +1 residual")

    # Rescaling a factor can create poles without a pole of the rank-one tensor.
    gauge = deepcopy(terms)
    for j, multiplier in enumerate((Fraction(1, 2), Fraction(2))):
        gauge[22][j] = [q * multiplier for q in gauge[22][j]]
    require(factor_orders(gauge[22]) == [-1, 1, 0]
            and all(sum(factor_orders(t)) == 0 for t in gauge)
            and not residuals(gauge),
            "M23 gauge (1/2, 2, 1), summand valuation 0, 729 coefficients over Q")

    # In contrast, two copies of M23/2 give genuine polar terms at length 24.
    split = deepcopy(terms)
    split[22][0] = [q / 2 for q in split[22][0]]
    split.append(deepcopy(split[22]))
    require([sum(factor_orders(t)) for t in split] == [0] * 22 + [-1, -1]
            and not residuals(split),
            "24 terms with two genuine poles of valuation -1, 729 coefficients over Q")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        controls(json.loads(Path(__file__).with_name("laderman.json").read_text()))
    elif len(sys.argv) == 2:
        ts = rationals(json.loads(Path(sys.argv[1]).read_text(encoding="utf-8-sig")))
        errors = residuals(ts)
        print(f"{len(ts)} terms over Q, {len(errors)} of 729 coefficients incorrect")
        print("Summand valuations at 2", [sum(factor_orders(t)) for t in ts])
        if errors:
            pos = next(iter(errors))
            print("First discrepancy, zero-based", pos, errors[pos])
            sys.exit(1)
    else:
        sys.exit("Usage: python independent.py [candidate.json]")
