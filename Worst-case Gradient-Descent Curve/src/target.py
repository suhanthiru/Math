"""Taylor--Hendrickx--Glineur, Section 4.1.3, normalized to L = R = 1.

Here kappa = mu/L, x_0 = 1, x_* = 0. The target is the NORM.
Integer and Fraction inputs give exact rational answers. For the PEP the
objective is its square. This file does not call any optimization solver.
"""
from fractions import Fraction as Q


def branches(n, h, kappa):
    """Return the two entries of the max, with removable singularities filled.

    p^n/(p^n+h*(1+p+...+p^(n-1))) avoids catastrophic cancellation.
    This is the *signed* THG first entry even when p < 0. It is only an
    extremal Huber breakpoint in the relevant regime p > 0.
    """
    if not isinstance(n, int) or n < 0 or not (0 <= h <= 2 and 0 <= kappa <= 1):
        raise ValueError("Require integer n >= 0, h in [0,2], kappa in [0,1].")
    p = 1 - kappa*h
    if n == 0:
        return Q(1), Q(1)
    num = p**n
    # For exact inputs avoid n separate powers during switch bisection.
    # Keep the direct sum for inexact inputs to avoid cancellation near 1.
    if isinstance(p, (int, Q)):
        geom = Q(n) if p == 1 else Q(1-num, 1-p)
    else:
        geom = sum(p**i for i in range(n))
    den = num + h*geom
    # den = 1 + h*(1-kappa)*sum_{i=0}^{n-1} p^i >= 1
    return num / den, abs(1-h)**n


def bracket(n, kappa, bits=72):
    """Dyadic/rational enclosure of the nontrivial switch, by exact bisection."""
    k = Q(kappa)
    if n < 1 or not 0 <= k <= 1:
        raise ValueError("Need n >= 1 and kappa in [0,1].")
    if k == 1:
        return Q(1), Q(1)
    lo, hi = Q(1), 2/(1+k)
    for _ in range(bits):
        mid = (lo + hi) / 2
        a, c = branches(n, mid, k)
        if a == c:
            return mid, mid
        if a < c:
            hi = mid
        else:
            lo = mid
    return lo, hi


def objective(x, kappa, tau=None):
    """Direct value and derivative. tau=None means the unit quadratic."""
    if tau is None or abs(x) <= tau:
        return x*x/2, x
    z = (1-kappa)*tau
    return kappa*x*x/2 + z*(abs(x)-tau/2), kappa*x + (z if x > 0 else -z)


def trajectory(n, h, kappa, tau=None):
    """Compute GD on the actual piecewise formula, without using its recurrence."""
    x, pts = Q(1), []
    for _ in range(n+1):
        f, g = objective(x, kappa, tau)
        pts.append((x, f, g))
        x = x - h*g
    return pts


def slack(i, j, kappa):
    """Twice the exact THG interpolation slack, using the original triples."""
    x, f, g = i
    y, v, d = j
    if kappa == 1:
        if (g-d != x-y) or 2*(f-v) != (g+d)*(x-y):
            raise ValueError("Incompatible unit-curvature data")
        return Q(0)
    return 2*(f-v-d*(x-y)) - (g-d)**2 - kappa*((x-y)-(g-d))**2/(1-kappa)


def check_examples(n, h, kappa):
    """Exact rank-one witnesses. Check every ordered pair, including the star."""
    h, k = Q(h), Q(kappa)
    a, c = branches(n, h, k)
    out = {}
    for name, tau, want in [('quadratic', None, c), ('huber', a, a)]:
        if tau is not None and (1-k*h <= 0 or k == 1):
            continue
        data = trajectory(n, h, k, tau)
        assert abs(data[-1][2]) == want
        if tau is not None:
            assert data[-1][0] == tau and min(t[0] for t in data) >= tau
            assert all(g == tau/(1-k*h)**(n-i) for i, (_, _, g) in enumerate(data))
        assert all(data[i+1][0] == x - h*g for i, (x, _, g) in enumerate(data[:-1]))
        full = data + [(Q(0), Q(0), Q(0))]
        slacks = [slack(i, j, k) for i in full for j in full if i is not j]
        assert min(slacks) >= 0
        # Gram matrix has the exact factorization v v^T.
        out[name] = dict(tau=tau, triples=data, gram_factor=[Q(1)] + [t[2] for t in data],
                         min_slack=min(slacks), final_norm=want)
    assert max(d['final_norm'] for d in out.values()) == max(a, c)
    return out
