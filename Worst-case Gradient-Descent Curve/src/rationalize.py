"""Rationalize an interior dual by rounding in its affine hull.

Choose a nearby dual in Decimal arithmetic, round to dyadics and impose
the function and kernel equations in Fraction arithmetic. Correctness is
decided exclusively by rational_check.py, which does not import this file.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from pathlib import Path
import json

from target import branches, bracket
from rational_check import verify


def dec(x):
    return D(x.numerator)/D(x.denominator)


def geom(p, n):
    a = [D(0)]
    for _ in range(n):
        a.append((1+a[-1])/p)
    return a


def approx(n, h, k, slow, bits):
    with localcontext() as ctx:
        ctx.prec = max(100, int(0.31*bits) + 40 + 4*n)
        p0, r0 = dec(1-k*h), dec(h-1)
        b0 = p0+r0
        lo, hi = D(0), p0 if slow else 1/r0
        # Bisection only proposes multipliers. Its accuracy is never trusted.
        for _ in range(4*ctx.prec):
            z = (lo+hi)/2
            if z == lo or z == hi:
                break
            p, r = (p0, z) if slow else (1/z, r0)
            if r**n*(1+(1+r)*geom(p, n)[-1]) < 1:
                lo = z
            else:
                hi = z
        z = (lo+hi)/2
        p, r = (p0, z) if slow else (1/z, r0)
        S = geom(p, n)
        a = [1+(1+r)*s for s in S]
        t = [r**(-j) for j in range(n+1)]
        A, B, C, E = [[D(0)]*(n+2) for _ in range(4)]
        K = (p+r)/(2*(1+r))
        v = D(1)
        for j in range(1, n+1):
            A[j] = (1+t[j])/v
            C[j] = (a[j]-1)/v
            B[j] = K*v*(a[j]-1)
            E[j] = K*v*(t[j]-1)
            v *= (a[j]-t[j])/(a[j]+t[j])
        scale = b0/(p+r) if slow else D(1)
        result = {}
        den = 2**bits
        for j in range(1, n+1):
            for i in range(j):
                extra = D(0)
                if slow and i+1 == j:
                    extra = (r-r0)/(p+r)*p**(1-j)*S[j]
                fwd = scale*(A[i+1]-A[i])*(B[j]-B[j+1])+extra
                bwd = scale*(C[i+1]-C[i])*(E[j]-E[j+1])+extra
                result[i, j] = Q(round(fwd*den), den)
                result[j, i] = Q(round(bwd*den), den)
        return result


def project(n, h, k, d, slow, lam):
    """Impose the null-vector equations using exact scalar operations."""
    p, r, star = 1-k*h, h-1, n+1
    lam[n, star] = d
    if slow:
        z = [h*sum(p**(-l) for l in range(1, n+1-i)) for i in range(n+1)]
        # Change entries in a single row. Using z[n-1] = h/p as the
        # divisor avoids products of unrelated geometric sums.
        i = n-1
        for j in range(n+1):
            if j == i:
                continue
            target = h*d*p**(-j-1) if j < n else -d*z[0]
            current = sum(w*(z[a] if a == j else -z[a])
                          for (a, b), w in lam.items() if a == j or b == j)
            lam[i, j] += (current-target)/z[i]
    else:
        w = [(-r)**i for i in range(n+1)]+[Q(0)]
        for i in range(n+1):
            # One adjacent arc changes exactly row i of M w.
            j = i+1 if i < n else n-1
            target = -h*(-r)**(-i-1) if i < n else (-r)**(-n)
            current = sum(a*(w[i]-w[t]) for (s, t), a in lam.items() if i == s)
            lam[i, j] += (target-current)/(w[i]-w[j])
    for j in range(n+1):
        # Set incoming flow from the minimizer.
        lam[star, j] = sum(w for (a, b), w in lam.items() if a == j) - \
                       sum(w for (a, b), w in lam.items() if b == j)
    return lam


def generate(n, h, k, verbose=True):
    a, c = branches(n, h, k)
    if a == c or h == 2:
        if a == c:
            from certificate import make_dual
            d, lam, _ = make_dual(n, h, k, 1-k*h, h)
        else:
            d = Q(1)
            lam = {}
            for i in range(n+1):
                lam[i, n+1] = lam[n+1, i] = Q(2 if i < n else 1)
        record = dict(n=n, h=str(h), kappa=str(k), d=str(d),
                      branch='tie' if a == c else 'fast', bits=0,
                      weights=[[i, j, str(w)] for (i, j), w in sorted(lam.items())])
        return record, verify(record)
    slow, d = a > c, 1/max(a, c)
    for bits in [48, 96, 192, 384, 768, 1536, 3072]:
        guess = approx(n, h, k, slow, bits)
        lam = project(n, h, k, d, slow, guess)
        record = dict(n=n, h=str(h), kappa=str(k), d=str(d), branch='slow' if slow else 'fast',
                      bits=bits, weights=[[i, j, str(w)] for (i, j), w in sorted(lam.items())])
        try:
            report = verify(record)
        except ValueError as exc:
            if str(exc) in ('kernel','uncancelled function coefficient'):
                raise
            if verbose:
                print('  retry', bits, exc, flush=True)
            continue
        return record, report
    raise ArithmeticError('no certificate at tested precisions')


def cases():
    root = Path('results/numerical')
    for rec in json.loads((root/'audit.json').read_text()):
        yield 'solver_'+str(rec['index']), rec['n'], Q(rec['h']), Q(rec['kappa'])
    for n, k in [(3, Q(1, 4)), (5, Q(1, 12)), (7, Q(0)), (11, Q(3, 5))]:
        lo, hi = bracket(n, k, 64)
        yield f'near_{n:02d}_left', n, lo, k
        yield f'near_{n:02d}_right', n, hi, k
    for label, n, h, k in [('small', 3, Q(1, 1000), Q(1, 10)),
                          ('p_zero', 5, Q(4, 3), Q(3, 4)),
                          ('negative_p', 7, Q(19, 10), Q(9, 10))]:
        yield label, n, h, k


if __name__ == '__main__':
    root = Path('results/rational')
    root.mkdir(parents=True, exist_ok=True)
    output = {}
    for name, n, h, k in cases():
        print(name, n, h, k, flush=True)
        record, report = generate(n, h, k)
        print('  exact', record['bits'], report, flush=True)
        (root/(name+'.json')).write_text(json.dumps(record, indent=1)+'\n', encoding='utf-8')
        output[name] = dict(bits=record['bits'], **report)
    Path('results/rational_summary.json').write_text(json.dumps(output, indent=2)+'\n')
