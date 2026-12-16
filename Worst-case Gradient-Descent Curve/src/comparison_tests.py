"""Rational adversarial checks for the sharp joint terminal region.

The test objectives are sums of squared positive parts of nonorthogonal
affine forms plus a quadratic. All computations use fractions, including
the endpoints of the comparison region after clearing square roots.
"""
from fractions import Fraction as Q
import json
from pathlib import Path
from random import Random

from stress import dot, add, scale
from target import branches, bracket, objective


def gradient(x, k, rows):
    rho = (1-k)/len(rows)
    f, g, active = k*dot(x, x)/2, scale(k, x), 0
    for u, b in rows:
        y = dot(x, u)-b
        if y > 0:
            c = rho*y/dot(u, u)
            f += c*y/2
            g = add(g, u, c)
            active += 1
    return f, g, active


def inside(n, h, k, x0, end):
    """Eliminate z in 2phi=s²+2sz-beta*z², 0<=z<=R-a*s, beta*z<=s."""
    slow, fast = branches(n, h, k)
    x, f, g = end
    s2, R2 = dot(g, g), dot(x0, x0)
    assert s2 <= max(slow, fast)**2*R2
    if slow < fast:
        return 'oscillatory'
    p, a, beta = 1-k*h, 1/slow, k/(1-k)
    z = add(x, g, -1)
    D2, B = dot(z, z), 2*f-s2
    assert 0 <= beta*D2 <= B <= 2*dot(g, z)-beta*D2
    S = sum(p**(-i) for i in range(1, n+1))
    lhs = p**(-n)*dot(x, x)+2*h*(1-k)*S*f+h*S*a*s2
    rhs = (1+a*beta)*D2+a*B+a*a*s2
    assert rhs <= lhs <= R2
    # Exact terminal objective and extra-gradient gap corollaries.
    assert 2*f <= branches(2*n, h, k)[0]*R2
    assert B*a*(2+beta*a) <= R2
    if beta and (1+beta*a)**2*s2 <= beta**2*R2:
        assert beta*B <= s2
        return 'curvature_cap'
    u = B+beta*R2+(2*a+beta*a*a)*s2
    assert 0 <= u and u*u <= 4*(1+beta*a)**2*R2*s2
    return 'radius_cap'


def random_tests():
    rng = Random(711012)
    counts, changed, pairs = {}, 0, 0
    for dim in [2, 5, 13, 31]:
        for n in [1, 3, 7]:
            for k in [Q(0), Q(1, 10), Q(3, 5), Q(99, 100)]:
                low, high = bracket(n, k, 20)
                for h in [Q(1, 100), Q(1), low, high, Q(19, 10)]:
                    x0 = [Q(rng.randint(-18, 18), 17) for _ in range(dim)]
                    # Mixed directions, different kinks. Repeated small
                    # integer normals keep the exact coefficients manageable.
                    rows = []
                    for j in range(7):
                        u = [Q(rng.randint(-2, 2)) for _ in range(dim)]
                        u[j % dim] = Q(1)
                        rows.append((u, Q(j % 3, 7)))
                    x = x0
                    data, seen = [], set()
                    for i in range(n+1):
                        f, g, active = gradient(x, k, rows)
                        data.append((x, f, g))
                        seen.add(active)
                        x = add(x, g, -h)
                    tag = inside(n, h, k, x0, data[-1])
                    changed += int(len(seen) > 1)
                    counts[tag] = counts.get(tag, 0)+1
                    data.append(([Q(0)]*dim, Q(0), [Q(0)]*dim))
                    for x, f, g in data:
                        for y, v, w in data:
                            dx, dg = add(x, y, -1), add(g, w, -1)
                            df = add(dg, dx, -k)
                            q = 2*(f-v-dot(w, dx))-k*dot(dx, dx)-dot(df, df)/(1-k)
                            assert q >= 0
                            pairs += 1
    return dict(classification=counts, active_count_changed=changed, ordered_pairs=pairs)


def inverse_tests():
    count = 0
    for n in [1, 2, 3, 5, 11]:
        for k in [Q(0), Q(1, 4), Q(9, 10), Q(999, 1000)]:
            for h in [Q(1, 100), Q(1), bracket(n, k, 36)[0]]:
                p, beta = 1-k*h, k/(1-k)
                slow, fast = branches(n, h, k)
                assert slow >= fast
                a = 1/slow
                for label, z in [('gradient', Q(0)), ('function', (a-1)/(2*a-1+beta*a*a)),
                                 ('prox', 1/(2+beta*a)), ('zero_break', 1/(1+beta*a)),
                                 ('interior', 1/(3*(1+beta*a)))]:
                    s = (1-z)/a
                    tau = s-beta*z
                    assert tau >= 0
                    x = Q(1)
                    for i in range(n+1):
                        f, g = objective(x, k, tau)
                        # Moreau envelope of beta*w²/2+tau*|w|.
                        w = max(Q(0), x-tau)/(1+beta)
                        assert x-w == g and 2*f == g*g+beta*w*w+2*tau*w
                        assert g == s*p**(i-n)
                        if i < n:
                            x -= h*g
                    assert x == z+s and 2*f == s*s+2*s*z-beta*z*z
                    assert inside(n, h, k, [Q(1)], ([x], f, [g])) != 'oscillatory'
                    if label == 'gradient':
                        assert g == slow
                    if label == 'function':
                        assert 2*f == branches(2*n, h, k)[0]
                    if label == 'prox':
                        assert a*(2+beta*a)*(2*f-g*g) == 1
                    count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    report = random_tests()
    report['scalar_representatives'] = inverse_tests()
    print(report)
    Path('results/comparison.json').write_text(json.dumps(report, indent=2)+'\n')
