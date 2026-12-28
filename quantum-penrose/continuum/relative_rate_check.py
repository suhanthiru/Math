"""Rational certification of the strictly nonlinear scattered rate p_S - p_0.

Import the radial interval transfer and thermal enclosures of notes 69 and 70.
Fixed point and rational arithmetic only. Binary floats are for display only.
"""
import argparse
from fractions import Fraction as Q

from rate_certificate import (PI, down, up, elementary, block_exp, transfer_grid,
                              transfer_bound, barrier_grid, slope_bound, tails)
from rate_bracket import HIGH, cold_lower

UNIT = 10**22
TERMS = 64


def remainder(x, g, upper):
    """Bound the nonlinear part of one entropy integrand in units 1/UNIT."""
    assert 0 <= x < 1 and 0 <= g <= 1
    bounds = up if upper else down
    rounding = UNIT-1 if upper else 0

    def multiply(a, b):
        return (a*b+rounding)//UNIT

    x1, g1 = bounds(UNIT*x), bounds(UNIT*g)
    gx, power, prefix, total = g1, UNIT, 0, 0
    for j in range(1, TERMS+1):
        gx = multiply(gx, g1)
        power = multiply(power, x1)
        prefix += power
        denominator = j*(j+1)*UNIT
        total += (gx*prefix + (denominator-1 if upper else 0))//denominator
    if upper:
        total += up(multiply(gx, g1)*x/((1-x)*(TERMS+1)))
    return total


def channel(ell, n, sub):
    radial = transfer_grid(ell, sub=sub) if ell < 2 else None
    barrier = barrier_grid(ell) if ell else None
    lower = upper = 0
    peak = Q(27, 256)+Q(4*ell*(ell+1), 27)
    for j in range(2*n):
        ka, kb = Q(j, n), Q(j+1, n)
        slope = slope_bound(kb, barrier) if barrier else None
        coef = Q(60) if not ell else (4/slope**2 if slope else 1/kb**2)
        lo, hi = Q(0), min(Q(1), coef*kb**2)
        if radial and kb <= (Q(1, 2) if ell == 0 else Q(3, 4)):
            lo, top = transfer_bound(ka, kb, *radial, two_sided=True)
            hi = min(hi, top)
        if ka**2 > peak:
            r = 1-peak/ka**2
            lo = max(lo, 4*r/(1+r)**2)
        assert 0 <= lo <= hi <= 1
        if lo:
            lower += remainder(cold_lower(4*HIGH*kb), lo, False)
        if ka:
            upper += remainder(1/(1+block_exp(4*PI*ka)), hi, True)
        else:
            assert not ell or slope
            upper += up(UNIT*coef**2*kb**3/(4*PI))
    factor = Q(2*ell+1, UNIT*n)
    return factor*lower/HIGH, factor*upper/PI


def run(n, sub):
    elementary()

    def atan(x, count):
        return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(count))
    assert 16*atan(Q(1, 5), 9)-4*atan(Q(1, 239), 2) < HIGH
    lo = hi = Q(0)
    for ell in range(10):
        l, u = channel(ell, n if ell < 2 else 256, sub)
        assert 0 <= l <= u
        print(f"ell {ell}  {float(l):.12g}  {float(u):.12g}", flush=True)
        lo += l
        hi += u
    tail = sum(tails())
    hi += tail
    scale = 10**9
    a, b = down(lo*scale), up(hi*scale)
    print("remaining upper allowance", float(tail))
    print("p_S - p_0 enclosure in units of 1e-9", a, b)
    assert 0 < a < b < 2_000_000
    if (n, sub) == (8192, 48):
        assert (a, b) == (617064, 738852)
    return a, b


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--bins", type=int, default=4096, choices=(1024, 2048, 4096, 8192, 16384))
    parser.add_argument("--sub", type=int, default=32, choices=(16, 24, 32, 48, 64))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O")
    run(args.bins, args.sub)
