"""Exact tests of the extremal extensions in Appendix C.

Use the original gradient-descent normalization L=R=1. All calculations
use fractions, including projection onto the polygon in a tilted plane.
There is no solver and this file does not import any certificate code.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path


def add(u, v):
    return tuple(a+b for a, b in zip(u, v, strict=True))


def sub(u, v):
    return tuple(a-b for a, b in zip(u, v, strict=True))


def mul(t, v):
    return tuple(t*a for a in v)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def sq(x):
    return dot(x, x)


O = (Q(0),)*3
E = mul(Q(1, 3), (2, 2, 1))
B = mul(Q(1, 3), (-2, 1, 2))
C = mul(Q(1, 3), (1, -2, 2))


def support(V, x):
    return max(dot(v, x) for v in V)


def candidates(V, x):
    """Vertices, nearest points on chords, and face projections."""
    yield from V
    for a, b in combinations(V, 2):
        v = sub(b, a)
        t = dot(sub(x, a), v)/sq(v)
        if 0 < t < 1:
            yield add(a, mul(t, v))
    for a, b, c in combinations(V, 3):
        v, w, u = sub(b, a), sub(c, a), sub(x, a)
        vv, ww, vw = sq(v), sq(w), dot(v, w)
        det = vv*ww-vw**2
        if det == 0:
            continue
        t = (dot(u, v)*ww-dot(u, w)*vw)/det
        s = (dot(u, w)*vv-dot(u, v)*vw)/det
        if t >= 0 and s >= 0 and t+s <= 1:
            yield add(a, add(mul(t, v), mul(s, w)))


@lru_cache(maxsize=1024)
def project(vertices, x):
    V = tuple(dict.fromkeys(vertices))
    for z in candidates(V, x):
        # This inequality certifies the nearest point on the whole hull.
        if all(dot(sub(x, z), sub(v, z)) <= 0 for v in V):
            return z
    raise ArithmeticError("No verified projection")


def physical(k, x, pair):
    value, grad = pair
    return x, k*sq(x)/2+(1-k)*value, add(mul(k, x), mul(1-k, grad))


def slack(k, a, b):
    x, f, g = a
    y, t, u = b
    dx = sub(x, y)
    dg = sub(g, u)
    return 2*(f-t-dot(u, dx))-sq(dg)-k*sq(sub(dx, dg))/(1-k)


def run(n, k, h, first, second):
    p, r = 1-k*h, h-1
    den = p**n+h*sum(p**j for j in range(n))
    progress, oscillation = p**n/den, abs(r)**n
    rate = max(progress, oscillation)
    assert first**2+second**2 == 1
    if first:
        assert progress == rate and p > 0
    if second:
        assert oscillation == rate and r > 0
    d, w = mul(first*rate, E), mul(second, B)
    D = (sub(d, mul(r, w)), add(d, w))
    K = (O,)+D
    Y = (O, sub(mul(first, E), d))
    polygon = K + tuple(add(z, Y[-1]) for z in D)
    assert project(K, d) == d

    def ends(x):
        z = project(K, x)
        y = project(Y, sub(x, d))
        low = dot(z, x)-sq(z)/2, z
        high = dot(d, y)+sq(sub(x, y))/2, sub(x, y)
        return low, high

    def region(x, u):
        return (sq(u)/2+support(K, sub(x, u)),
                dot(u, x)-sq(u)/2-support(Y, sub(u, d)))

    # Run the actual two endpoints from x_0. Check both gradients, values
    # and the claimed transformed trajectory before testing extra points.
    x = add(mul(first, E), w)
    history = [(O, Q(0), O)]
    for i in range(n+1):
        low, high = ends(x)
        assert low == high
        a, u = low
        y = sub(x, u)
        assert u == add(d, mul((-r)**i, w))
        assert y == (mul(h*sum(p**(-j) for j in range(1, n-i+1)), d) if first else O)
        assert a == dot(d, y)+sq(u)/2
        history.append((x, a, u))
        f = physical(k, x, low)
        if i < n:
            x = sub(x, mul(h, f[2]))
    assert sq(f[2]) == rate**2
    samples = [physical(k, x, (a, u)) for x, a, u in history]
    assert all(slack(k, a, b) >= 0 for a, b in product(samples, repeat=2))
    points = set(polygon + Y + (d,) + tuple(i[0] for i in history))
    points.update(mul(Q(1, 2), add(a, b)) for a, b in combinations(polygon, 2))
    for t, s in product([Q(-1, 5), Q(0), Q(1, 5), Q(2, 3), Q(1)],
                        [Q(-1, 3), Q(0), Q(1, 4), Q(3, 5)]):
        x = add(mul(t, E), mul(s, B))
        points.add(x)
        points.add(add(x, mul(Q(1, 7), C)))
    forced = outside = admissible = rejected = 0
    for x in sorted(points):
        low, high = ends(x)
        center = project(polygon, x)
        delta2 = sq(sub(x, center))
        assert 2*(high[0]-low[0]) == delta2
        assert sub(high[1], low[1]) == sub(x, center)
        assert (high[1] == low[1]) == (x == center)
        left, right = physical(k, x, low), physical(k, x, high)
        assert 2*(right[1]-left[1]) == (1-k)*delta2
        assert sq(sub(right[2], left[2])) == (1-k)**2*delta2
        if x == center:
            forced += 1
        else:
            outside += 1
        center_pair = ends(center)
        assert center_pair[0] == center_pair[1]
        middle = mul(Q(1, 2), add(low[1], high[1]))
        lo, hi = region(x, middle)
        assert lo <= hi
        eps = Q(1, 10**25)
        for t, u in {low, high, (lo, middle), (hi, middle), ((lo+hi)/2, middle),
                     (lo-eps, middle), (hi+eps, middle)}:
            lower, upper = region(x, u)
            probe = physical(k, x, (t, u))
            # Compare the two extrema of the slacks in original units
            # with the support-function test for one added sample.
            down = min(slack(k, probe, a) for a in samples)
            up = min(slack(k, a, probe) for a in samples)
            assert down == 2*(1-k)*(t-lower)
            assert up == 2*(1-k)*(upper-t)
            if not lower <= t <= upper:
                assert min(up, down) == -2*(1-k)*eps
                rejected += 1
                continue
            admissible += 1
            assert min(up, down) >= 0
            # Check every active supporting plane used by the explicit
            # Moreau extension at the old proximal points and the new one.
            v = sub(x, u)
            intercept = t-sq(u)/2-dot(u, v)
            assert support(K, v) <= dot(u, v)+intercept
            for a, b, c in history:
                y = sub(a, c)
                assert dot(u, y)+intercept <= support(K, y) == dot(c, y) == b-sq(c)/2
            # The gradient ball centered at the nearest forced point.
            diff = sub(u, center_pair[0][1])
            assert sq(sub(mul(2, diff), sub(x, center))) <= delta2
        if x == center:
            assert low == high
    assert forced and outside and rejected == 2*len(points)
    return dict(N=n, kappa=str(k), h=str(h), first=str(first), second=str(second),
                forced=forced, outside=outside, admissible=admissible, rejected=rejected)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert sq(E) == sq(B) == sq(C) == 1 and dot(E, B) == dot(E, C) == dot(B, C) == 0
    first = (Q(1), Q(0))
    second = first[::-1]
    mixed = Q(4, 5), Q(3, 5)
    cases = [(2, Q(0), Q(1, 2), first), (3, Q(1, 4), Q(6, 5), first),
             (3, Q(999, 1000), Q(1), first), (4, Q(0), Q(19, 10), second),
             (3, Q(1, 4), Q(3, 2), second), (2, Q(3, 4), Q(4, 3), second),
             (3, Q(9, 10), Q(8, 5), second)]
    for n, k, h in [(2, Q(0), Q(3, 2)), (1, Q(1, 4), Q(4, 3)),
                    (2, Q(3, 8), Q(4, 3))]:
        cases.extend((n, k, h, split) for split in [first, second, mixed])
    records = [run(n, k, h, *split) for n, k, h, split in cases]
    totals = {key: sum(r[key] for r in records)
              for key in ("forced", "outside", "admissible", "rejected")}
    report = dict(totals=totals, runs=records)
    Path('results/extensions.json').write_text(json.dumps(report, indent=2)+'\n',
                                               encoding='utf-8', newline='\n')
    print(len(records), "histories checked,", totals)


if __name__ == "__main__":
    main()
