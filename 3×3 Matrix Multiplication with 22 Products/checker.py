"""Check 3 x 3 multiplication on all 729 coefficients, over Q or Z/nZ.

A JSON candidate is a list of [a,b,c] terms. All three vectors have length
nine, row-major. c encodes output coefficients, not the transposed trace dual.
Use JSON integers or quoted rational numbers. Python callers may also pass
fractions.Fraction. A modular run requires each scalar denominator to be a unit.

The M1..M23 signs and order in laderman.json follow the presentation of
Laderman's scheme on slide 5 of M. Kauers,
https://www.algebra.uni-linz.ac.at/people/mkauers/publications/kauers19d.pdf#page=24
Original algorithm: J. D. Laderman, Bull. Amer. Math. Soc. 82 (1976), 126-128.
"""

import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def scalar(value, modulus):
    if type(value) is int:
        return value if modulus is None else value % modulus
    if not isinstance(value, (str, Fraction)):
        raise ValueError(f"expected integer or exact rational, got {value!r}")
    q = Fraction(value)
    if modulus is None:
        return q
    try:
        inverse = pow(q.denominator, -1, modulus)
    except ValueError as exc:
        raise ValueError(f"{q} is undefined modulo {modulus}") from exc
    return q.numerator * inverse % modulus


def parse(terms, modulus=None):
    if modulus is not None and (type(modulus) is not int or modulus < 2):
        raise ValueError("modulus must be an integer >= 2")
    if not isinstance(terms, (list, tuple)):
        raise ValueError("expected a list of terms")
    clean = []
    for i, term in enumerate(terms, 1):
        if not isinstance(term, (list, tuple)) or len(term) != 3:
            raise ValueError(f"term {i} must have three factors")
        vectors = []
        for v in term:
            if not isinstance(v, (list, tuple)) or len(v) != 9:
                raise ValueError(f"term {i} must contain vectors of length nine")
            vectors.append(tuple(scalar(x, modulus) for x in v))
        clean.append(tuple(vectors))
    return clean


def check(terms, modulus=None):
    """Return the nonzero residuals T_candidate - T_MM, keyed by (p,q,s)."""
    clean = parse(terms, modulus)
    residuals = {}
    for p, q, s in product(range(9), repeat=3):
        # E_ij E_kl = delta_jk E_il
        i, j = divmod(p, 3)
        k, ell = divmod(q, 3)
        target = int(j == k and s == 3 * i + ell)
        error = sum(a[p] * b[q] * c[s] for a, b, c in clean) - target
        if modulus is not None:
            error %= modulus
        if error:
            residuals[p, q, s] = error
    return residuals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--terms", type=int, help="require exactly this many listed products")
    parser.add_argument("--mod", type=int, metavar="N", help="work modulo N instead of over Q")
    args = parser.parse_args()
    try:
        terms = json.loads(args.candidate.read_text(encoding="utf-8-sig"))
        errors = check(terms, args.mod)
    except (OSError, ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    if args.terms is not None and len(terms) != args.terms:
        parser.error(f"expected {args.terms} terms, found {len(terms)}")
    domain = "Q" if args.mod is None else f"Z/{args.mod}Z"
    print(f"{args.candidate} over {domain}, {len(terms)} listed terms, "
          f"{len(errors)} of 729 coefficients incorrect")
    if errors:
        pos = next(iter(errors))
        print(f"First residual at (A,B,output) = {pos}, zero-based, value {errors[pos]}")
    return int(bool(errors))


if __name__ == "__main__":
    raise SystemExit(main())
