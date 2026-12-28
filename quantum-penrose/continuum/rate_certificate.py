"""Integer and rational certificate for a Schwarzschild scalar rate, note 69.

Use Python 3.10 or newer without -O. Floating point is only for display.
No numerical ODE package or measured transmission data are used.
"""
import argparse
import math
from fractions import Fraction as Q

S = 1 << 52
PI = Q(314159, 100000)  # lower bound
DEN = 10**16


def down(q):
    return q.numerator // q.denominator


def up(q):
    return -down(-q)


def exp_low(x, order=68):
    assert x >= 0
    z = Q(1)
    for j in range(order, 0, -1):
        z = 1 + x*z/j
    return z


def elementary():
    # Machin formula, alternating partial sums.
    def atan(u, n):
        return sum((-1)**j * u**(2*j+1)/(2*j+1) for j in range(n))
    assert PI < 16*atan(Q(1, 5), 8) - 4*atan(Q(1, 239), 3)
    assert exp_low(Q(32, 25)) > 3
    assert exp_low(4*PI*2) > 10**10


def log_bounds(a, b):
    # log(b/a)=2*atanh(t); bound all omitted terms with a geometric series.
    t = (b-a)/(b+a)
    assert 0 < t < Q(1, 7)
    z = 2*sum(t**j/j for j in range(1, 23, 2))
    return z, z + 2*t**23/(23*(1-t*t))


def value(d, L):
    return d*(1 + L*(1+d))/(1+d)**4


def transfer_grid(ell, sub=16):
    start = [12, 10][ell]
    L = ell*(ell+1)
    ds = [Q(j, sub*(1 << t)) for t in range(start, 0, -1)
          for j in range(sub, 2*sub)]
    ds += [1+Q(j, sub) for j in range(8*sub)]
    ds += [9+Q(4*j, sub) for j in range(4*sub+1)]
    initial = up(S*value(ds[0], L))
    rows = []
    for a, b in zip(ds, ds[1:]):
        d, e = log_bounds(a, b)
        h = down(S*(b-a+d))
        assert 0 < h and S*(b-a+e) <= h+2 < S//2
        u, v = 1/(1+a), 1/(1+b)
        integral = (u-v)*(L+(u+v)/2)
        mean = down(S*integral/(b-a+e))
        assert S*integral/(b-a+d) <= mean+2
        left, right = value(a, L), value(b, L)
        def derivative_sign(d):
            return (1-2*d)*L*(1+d)+1-3*d
        vmax = max(left, right)
        if derivative_sign(a) > 0 > derivative_sign(b):
            vmax = b*(L*u**3 + u**4)
        oscillation = up(S*(vmax-min(left, right)))
        rows.append((h, mean, oscillation, up(S*right) if b>=1 else None))
    return initial, rows


def transfer_bound(ka, kb, initial, rows, two_sided=False):
    # Fixed point unit 1/S. l,u denote k^2. Point potential bounds at
    # the two probe radii point outwards, so l - V is rounded down.
    assert (S*ka**2).denominator == (S*kb**2).denominator == 1
    l, u = int(S*ka**2), int(S*kb**2)
    assert (l+u) % 2 == 0
    center, delta = (l+u)//2, (u-l)//2
    w0 = l-initial
    if w0 <= 0:
        return (Q(0), Q(1)) if two_sided else Q(1)
    # Column i of the real transfer has center (xi,zi) and radii (pi,ri).
    x0, z0, x1, z1 = S, 0, 0, S
    p0 = p1 = r0 = r1 = 0
    upper = None
    best = 2*S**2  # floor for the squared Frobenius norm at infinity
    S2, S3, S4 = S**2, S**3, S**4
    S5, S6, S7 = S**5, S**6, S**7
    for h, mean, osc, right in rows:
        q = mean-center
        W = abs(q)+osc+delta+4
        assert W < 2*S and abs(q) < S
        h2, h3 = h*h, h*h*h
        a = S + q*h2//(2*S2)
        b = h + q*h3//(6*S3)
        c = q*h//S + q*q*h3//(6*S4)
        H = h+2
        h2, h3 = H*H, H**3
        WH2 = W*h2
        # Floor operations plus 100 ticks everywhere allow for rounding
        # of means, lengths and final center coefficients (note 69).
        A = 100 + (osc+2*delta)*h2//(4*S2) + WH2**2//(22*S5)
        B = 100 + (osc+delta)*h3//(6*S3) + WH2**2*H//(100*S6)
        C = (100 + delta*H//S + W*(osc+delta)*h3//(3*S4)
             + W*WH2**2*H//(100*S7))
        assert a > 0 and b > 0
        aa, bb, cc = a+A, b+B, abs(c)+C
        p0, r0 = ((aa*p0 + bb*r0 + A*abs(x0) + B*abs(z0))//S+2,
                  (cc*p0 + aa*r0 + C*abs(x0) + A*abs(z0))//S+2)
        p1, r1 = ((aa*p1 + bb*r1 + A*abs(x1) + B*abs(z1))//S+2,
                  (cc*p1 + aa*r1 + C*abs(x1) + A*abs(z1))//S+2)
        x0, z0, x1, z1 = ((a*x0+b*z0)//S, (c*x0+a*z0)//S,
                          (a*x1+b*z1)//S, (c*x1+a*z1)//S)
        if right is not None and right < l:
            w1 = l-right
            xx = max(0, abs(x0)-p0)**2 + w0*max(0, abs(x1)-p1)**2//S
            zz = max(0, abs(z0)-r0)**2 + w0*max(0, abs(z1)-r1)**2//S
            best = max(best, (w1*xx + S*zz)//u)
            if two_sided:
                # Opposite pair of energy inequalities, all magnitudes high.
                # Input diagonal (k/sqrt(QA), k), output (1,1/sqrt(QB)).
                hi1 = ((abs(x0)+p0)**2*u+w0-1)//w0 + ((abs(x1)+p1)**2*u+S-1)//S
                hi2 = ((abs(z0)+r0)**2*u+w0-1)//w0 + ((abs(z1)+r1)**2*u+S-1)//S
                hi = hi1 + (hi2*S+w1-1)//w1
                upper = hi if upper is None else min(hi, upper)
    g_hi = Q(4*S2, 2*S2+best)
    if not two_sided:
        return g_hi
    g_lo = Q(0) if upper is None else Q(4*S2, 2*S2+upper)
    assert 0 <= g_lo <= g_hi <= 1
    return g_lo, g_hi


def barrier_grid(ell):
    # Only the interior of a single forbidden interval is needed. For
    # constant lower q>=0 use a lower polynomial in q*h^2 for cosh/sinh.
    ds = [Q(j, 8)*Q(2)**t for t in range(-12, 10) for j in range(8, 16)]
    V = [value(d, ell*(ell+1)) for d in ds]
    return [(down(S*min(c, d)), down(S*(b-a)*(1 + 2/(a+b))))
            for a, b, c, d in zip(ds, ds[1:], V, V[1:])]


def slope_bound(kb, grid):
    k2 = up(S*kb*kb)
    x, z = S, 0
    for v, h in grid:
        q = v-k2
        if q <= 0:
            continue
        t = q*h*h//(S*S)
        a = S+t//2+t*t//(24*S)
        b = (S+t//6+t*t//(120*S))*h//S
        x, z = (a*x+b*z)//S, (a*z+q*b*x//S)//S
    return Q(z, S)


def block_exp(x):
    # Lower bound at 0<=x<=26. Integer flooring throughout.
    assert 0 <= x <= 26
    z = S + down(S*x/2**21)
    for _ in range(21):
        z = z*z//S
    return Q(z-S, S)


def main_part(ell):
    if ell <= 1:
        n = 512
        initial, rows = transfer_grid(ell)
    else:
        n = 128
    if ell:
        grid = barrier_grid(ell)
    total = 0
    for j in range(2*n):
        ka, kb = Q(j, n), Q(j+1, n)
        if ell == 0:
            coef = Q(60)
        else:
            slope = slope_bound(kb, grid)
            coef = 4/slope**2 if slope else 1/kb**2
        gamma = min(Q(1), coef*kb**2)
        if (ell == 0 and kb <= Q(1, 2)) or (ell == 1 and kb <= Q(3, 4)):
            gamma = min(gamma, transfer_bound(ka, kb, initial, rows))
        if ka:
            z = 4*PI*ka
            upper = gamma*(z+gamma)/block_exp(z)
        else:
            assert ell == 0 or slope > 0
            upper = coef*kb**2 + coef**2*kb**3/(4*PI)
        total += up(DEN*upper)
    return Q((2*ell+1)*total, n*DEN)/PI


def tails():
    a, b = Q(5, 4), Q(16, 5)
    c = Q(4, 25)
    assert min((r-1)/r**3 for r in (a, b)) - Q(1, 25) > c*c
    t = (b-a)/(a+b-2)
    assert b-a + 2*sum(t**j/j for j in range(1, 19, 2)) > 4
    # sinh(0.64 ell)>exp(0.64 ell)/3, exp(1.28)>3.
    slope_sum = 36*Q(21, 100)*Q(3, 2)/c**2/3**10
    # Integral of u^2(1+u)/(exp u - 1) <= 2*zeta(3)+6*zeta(4)
    # with the integral test. k=u/(4 pi).
    angular = slope_sum*(2*Q(3, 2) + 6*Q(4, 3))/(64*PI**4)
    # For k>=2 apply N<=80 k^2 and u=4*pi*k>25. The integral
    # of u^2(1+u) exp(-u) from 25 is (25^3+4*25^2+8*25+8)e^-25.
    assert exp_low(Q(25)) > 10**10
    high = 80*Q(25**3+4*25**2+8*25+8, 10**10-1)/(64*PI**4)
    return angular, high


def run():
    elementary()
    total = Q(0)
    for ell in range(10):
        z = main_part(ell)
        print(f"ell={ell}: {float(z):.12g}", flush=True)
        total += z
    angular, high = tails()
    print(f"angular tail: {float(angular):.12g}   high k: {float(high):.12g}")
    total += angular+high
    bound = Q(up(10**8 * total), 10**8)
    print("certified p_S <=", bound, "=", float(bound))
    print("1/45 - 2 p_S >=", float(Q(1, 45)-2*bound))
    assert bound < Q(1, 90)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O")
    run()
