"""Evaluate the sharp curve and enclose its minimizing step.

Example: python -S src/evaluate.py 3 1/4 3/2 --L 5 --R 2
Fractions and decimals are read exactly. Bisection uses rational arithmetic.
"""
import argparse
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as Q

from target import branches, bracket


def interval(lo, hi, digits):
    """Decimal endpoints are rounded outwards, with no binary conversion."""
    if lo > hi:
        raise ValueError("Disordered interval")
    with localcontext() as ctx:
        ctx.prec = digits
        ctx.rounding = ROUND_FLOOR
        lower = Decimal(lo.numerator)/Decimal(lo.denominator)
        ctx.rounding = ROUND_CEILING
        upper = Decimal(hi.numerator)/Decimal(hi.denominator)
    if lower == upper:
        return str(lower)
    return f"[{lower}, {upper}]"


def exact(x, digits):
    # Compact display even when a long product has thousands of digits.
    if max(x.numerator.bit_length(), x.denominator.bit_length()) < 300:
        return str(x)
    return interval(x, x, digits)


def enclose(n, k, digits):
    """Enclose h_* and the optimal factor via the increasing branch."""
    lo, hi = bracket(n, k, 4*digits+32)
    left = branches(n, lo, k)
    right = branches(n, hi, k)
    if not (left[0] >= left[1] and right[0] <= right[1]):
        raise ArithmeticError("Unverified switch bracket")
    return lo, hi, (lo-1)**n, (hi-1)**n


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("N", type=int, help="number of updates")
    arg.add_argument("kappa", type=Q, help="mu/L, between 0 and 1")
    arg.add_argument("h", type=Q, nargs="?", help="optional normalized step")
    arg.add_argument("--L", type=Q, default=Q(1), help="smoothness (default 1)")
    arg.add_argument("--R", type=Q, default=Q(1), help="initial radius (default 1)")
    arg.add_argument("--digits", type=int, default=13, help="decimal precision (2 to 60)")
    opts = arg.parse_args()
    n, k, h, L, R, d = opts.N, opts.kappa, opts.h, opts.L, opts.R, opts.digits
    if n < 0 or not 0 <= k <= 1 or L <= 0 or R < 0 or not 2 <= d <= 60:
        arg.error("Use N >= 0, kappa in [0,1], L > 0, R >= 0 and 2 to 60 digits.")
    if h is not None and h < 0:
        arg.error("Use h >= 0.")

    def display(label, x):
        s = exact(x, d)
        print(label, "in" if s.startswith("[") else "=", s)

    if h is not None:
        display("Actual step h/L", h/L)
        if h <= 2:
            p = 1-k*h
            a, c = branches(n, h, k)
            display("First term P_N", a)
            display("Quadratic term", c)
            rate = max(a, c)
            if n > 0 and k < 1 and p > 0 and a >= c:
                display("Attaining Huber breakpoint", R*a)
            if c == rate:
                print("The L-quadratic attains the bound.")
        else:
            rate = (h-1)**n
            print("Above the conjectured domain the L-quadratic attains the bound.")
        display("Worst-case final norm", L*R*rate)
    if n == 0 or R == 0:
        print("Every nonnegative step minimizes the worst-case norm.")
        display("Minimum worst-case norm", L*R if n == 0 else Q(0))
        return
    lo, hi, low, high = enclose(n, k, d)
    for label, lower, upper in (
            ("Minimizing normalized step h_*", lo, hi),
            ("Minimizing actual step h_*/L", lo/L, hi/L),
            ("Minimum worst-case norm", L*R*low, L*R*high)):
        text = interval(lower, upper, d)
        print(label, "in" if text.startswith("[") else "=", text)


if __name__ == "__main__":
    main()
