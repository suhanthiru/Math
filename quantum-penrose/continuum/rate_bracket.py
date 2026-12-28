"""Two-sided validation of energy and entropy coefficients, note 70.

All proof arithmetic is by integer rounding or rational inequalities.
"""
import argparse
from fractions import Fraction as Q
from rate_certificate import (
    S, PI, DEN, down, up, elementary, block_exp, transfer_grid, transfer_bound,
    barrier_grid, slope_bound, main_part, tails
)

HIGH = Q(314160, 100000)


def cold_lower(a):
    # (1-a/2^21)^(2^21) <= exp(-a)
    assert 0 <= a <= 26
    result = S-up(S*a/2**21)
    for _ in range(21):
        result = result*result//S
    return Q(result, S)


def entropy_factor(a, x, t, upper, J=8):
    # Bound at a fixed endpoint. x encloses exp(-a) on the desired side.
    assert 0 <= x < 1 and 0 <= t <= 1
    energy = t*a*x/(1-x)
    d = energy
    g, p, q = t, Q(1), Q(0)
    for j in range(1, J+1):
        g *= t
        p *= x
        q += p
        d += g*q/(j*(j+1))
    if upper:
        d += g*t*x/((J+1)*(1-x))
    return energy, d


def bracket(ell, n=2048, sub=24):
    G = transfer_grid(ell, sub=sub)
    if ell == 1:
        H = barrier_grid(ell)
    sums = [0, 0, 0, 0]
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
            assert 0 <= g0 <= g1
        # Above-barrier lower bound from monotonicity of the two energies.
        # V0<=27/256 and (y-1)/y^3<=4/27. No asymptotic phases are used.
        peak = Q(27, 256) + 4*Q(ell*(ell+1), 27)
        if ka**2 > peak:
            ratio = 1-peak/ka**2
            g0 = max(g0, 4*ratio/(1+ratio)**2)
        assert 0 <= g0 <= g1
        if g0:
            a = 4*HIGH*kb
            e0, d0 = entropy_factor(a, cold_lower(a), g0, False)
            sums[0] += down(e0*DEN)
            sums[2] += down(d0*DEN)
        if ka:
            a = 4*PI*ka
            e1, d1 = entropy_factor(a, 1/(1+block_exp(a)), g1, True)
        else:
            assert ell == 0 or slope
            e1 = coef*kb**2
            d1 = e1 + coef**2*kb**3/(4*PI)
        sums[1] += up(e1*DEN)
        sums[3] += up(d1*DEN)
    return [Q((2*ell+1)*v, DEN*n) / (PI if i%2 else HIGH) for i, v in enumerate(sums)]


def run(n):
    elementary()
    def atan(u, terms):
        return sum((-1)**j*u**(2*j+1)/(2*j+1) for j in range(terms))
    assert 16*atan(Q(1, 5), 9) - 4*atan(Q(1, 239), 2) < HIGH
    sums = [Q(0)]*4
    for ell in (0, 1):
        z = bracket(ell, n=n)
        print(ell, [float(x) for x in z], flush=True)
        sums = [v+w for v, w in zip(sums, z)]
    rest = sum(main_part(ell) for ell in range(2, 10)) + sum(tails())
    print("upper contribution for the rest", float(rest))
    for i in (1, 3):
        sums[i] += rest
    values = [Q((up if i%2 else down)(10**8*v), 10**8) for i, v in enumerate(sums)]
    print("p_0 and p_S brackets:", *(f"{float(v):.8f}" for v in values))
    print("crossing ranges for s/log x:")
    for i in (0, 2):
        print(*(float(1/(45*values[i+j])) for j in (1, 0)))
    assert 0 < values[0] < values[1] < Q(1, 90)
    assert 0 < values[2] < values[3] < Q(1, 90)
    return values


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--bins", type=int, default=2048, choices=(1024, 2048, 4096, 8192))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O")
    run(args.bins)
