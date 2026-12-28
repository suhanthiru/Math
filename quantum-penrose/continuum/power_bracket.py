"""Rational bounds on optimized and correlated Schwarzschild current rates.
Run python -B continuum/power_bracket.py --check --bins 4096
Use the transfer intervals and elementary estimates in notes 69 and 70.
"""
import argparse
from fractions import Fraction as Q
from math import isqrt

from rate_certificate import (S, PI, DEN, down, up, elementary, block_exp,
                              transfer_grid, transfer_bound, barrier_grid,
                              slope_bound, main_part, tails)
from rate_bracket import HIGH, cold_lower

# Positive polynomials in w = 1-u/n. The derivative of each nonlinear
# term is nonnegative in w. Covers all incident intensities 0 <= u <= n.
ORDER = 8
GRID = 128
SCALE = GRID**(ORDER+1)
WEIGHTS = [[i**(j+1)*GRID**(ORDER-j) for j in range(1, ORDER+1)]
           for i in range(GRID+1)]


def rates(a, x, gamma, upper):
    assert 0 <= x < 1 and 0 <= gamma <= 1
    rnd = up if upper else down
    n = x/(1-x)
    # Use rational upper and lower approximations for sqrt(1-gamma).
    z = isqrt(down(S*S*(1-gamma)))
    assert Q(z*z, S*S) <= (1-gamma) < Q((z+1)**2, S*S)
    root = Q(z if upper else z+1, S)
    corr = rnd(DEN*a*n*gamma/(1+root)**2)
    base = rnd(DEN*a*n*gamma)
    slope = rnd(DEN*a*n*(1-gamma))
    # For a lower bound, if the derivative at w=1 is nonpositive
    # the polynomial is minimized at w=1.
    coeff, xp, psum, gp = [], Q(1), Q(0), gamma
    for j in range(1, ORDER+1):
        xp *= x
        psum += xp
        gp *= gamma
        coeff.append(rnd(DEN*gp*psum/(j*(j+1))))
    if upper:
        # Tail <= n*(gamma*w)^(ORDER+2)/(ORDER+1).
        # Charge w^(ORDER+1) >= w^(ORDER+2) in the last coefficient.
        coeff[-1] += up(DEN*n*gp*gamma/(ORDER+1))
    derivative = sum((j+2)*v for j, v in enumerate(coeff)) - slope
    if derivative <= 0:
        return base, base + sum(coeff), corr
    # Upper: minimize over sampled points w=i/GRID.
    # Lower: on a cell, bound (1-w) from the right, w^j from the left.
    inc = 0 if upper else 1
    v = min(slope*(GRID-i-inc)*(SCALE//GRID) +
            sum(x*y for x, y in zip(coeff, WEIGHTS[i]))
            for i in range(GRID+1-inc))
    return base, base + (v+int(upper)*(SCALE-1))//SCALE, corr


def bracket(ell, n, sub):
    G = transfer_grid(ell, sub=sub)
    if ell:
        H = barrier_grid(ell)
    lo = [0]*3
    hi = [0]*3
    for j in range(2*n):
        ka, kb = Q(j, n), Q(j+1, n)
        if ell == 0:
            coef = Q(60)
        else:
            slope = slope_bound(kb, H)
            coef = 4/slope**2 if slope else 1/kb**2
        g0, g1 = Q(0), min(Q(1), coef*kb**2)
        if kb <= (Q(1, 2) if ell == 0 else Q(3, 4)):
            g0, top = transfer_bound(ka, kb, *G, two_sided=True)
            g1 = min(g1, top)
        peak = Q(27, 256) + 4*Q(ell*(ell+1), 27)
        if ka**2 > peak:
            rr = 1-peak/ka**2
            g0 = max(g0, 4*rr/(1+rr)**2)
        assert 0 <= g0 <= g1 <= 1
        if g0:
            a = 4*HIGH*kb
            lo = [p+q for p, q in zip(lo, rates(a, cold_lower(a), g0, False))]
        if ka:
            a = 4*PI*ka
            vals = rates(a, 1/(1+block_exp(a)), g1, True)
        else:
            assert ell == 0 or slope
            first = coef*kb**2
            vals = (up(DEN*first), up(DEN*(first+coef**2*kb**3/(4*PI))),
                    up(DEN*first))
        hi = [p+q for p, q in zip(hi, vals)]
    lower = [Q((2*ell+1)*v, DEN*n)/HIGH for v in lo]
    upper = [Q((2*ell+1)*v, DEN*n)/PI for v in hi]
    return list(zip(lower, upper))


def run(n, sub):
    elementary()
    def atan(u, terms):
        return sum((-1)**j*u**(2*j+1)/(2*j+1) for j in range(terms))
    assert 16*atan(Q(1, 5), 9) - 4*atan(Q(1, 239), 2) < HIGH
    sums = [[Q(0), Q(0)] for _ in range(3)]
    for ell in (0, 1):
        z = bracket(ell, n, sub)
        print(ell, [[float(x) for x in w] for w in z], flush=True)
        for pair, atom in zip(sums, z):
            for i in range(2):
                pair[i] += atom[i]
    rest = sum(main_part(ell) for ell in range(2, 10)) + sum(tails())
    for pair, label in zip(sums, ("p0", "optimized", "correlated")):
        pair[1] += rest
        pair[0] = Q(down(pair[0]*10**8), 10**8)
        pair[1] = Q(up(pair[1]*10**8), 10**8)
        assert 0 < pair[0] <= pair[1] < Q(1, 90)
        print(label, *(f"{float(x):.8f}" for x in pair))
        print("duration ratio bounds", *(float(1/(45*x)) for x in reversed(pair)))
    if n >= 4096 and sub >= 24:
        assert sums[1][0] > Q(1, 135)
    return sums


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--bins", type=int, default=4096, choices=(1024,2048,4096,8192,16384))
    parser.add_argument("--sub", type=int, default=24, choices=(24,32,48,64))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O")
    run(args.bins, args.sub)
