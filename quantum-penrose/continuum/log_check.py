"""Numerical comparison of Schwarzschild scalar coefficients of log(R/l_P)."""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
import argparse
import math
from scipy.integrate import solve_ivp
from scipy.special import wrightomega, xlogy, roots_legendre
import numpy as np


def coefficients(ell, k, weights, xmax):
    L = ell*(ell+1)
    def rhs(x, vector):
        y = 1 + wrightomega(x-1.)
        potential = (y-1)*(1+L*y)/y**4
        return np.r_[vector[k.size:], (potential-k**2)*vector[:k.size]]
    # The left and right plane-wave projections give |t|^(-2) and
    # |r/t|^2. The combination avoids negative 1-gamma at high frequency.
    s = solve_ivp(rhs, (-32., xmax), np.r_[np.ones(k.size), -1j*k],
                  t_eval=[xmax], method="DOP853", rtol=3.e-11, atol=3.e-13)
    assert s.success
    f, fp = np.split(s.y[:, -1], 2)
    transmit = 4/abs(f+1j*fp/k)**2
    reflect = transmit*abs(f-1j*fp/k)**2/4
    wr = np.max(abs(transmit+reflect-1))
    reflect = reflect/(transmit+reflect)
    transmit = 1-reflect
    n = 1/np.expm1(4*np.pi*k)
    def g(z):
        return np.log1p(z)+xlogy(z, 1+z)-xlogy(z, z)
    measure = weights*(2*ell+1)/np.pi
    p_0 = np.dot(measure, (4*np.pi*k)*n*transmit)
    p_S = np.dot(measure, g(n)-g(n*reflect))
    chord = np.dot(measure, g(n)*transmit)
    return np.array([p_0, p_S, chord, wr])


def grid(n):
    t, k = roots_legendre(n)
    cuts = np.array([0., .025, .125, .25, .45, .65, .85, 1.2, 1.6, 2., 2.6, 3.2])
    step = np.diff(cuts)[:, None]/2
    return (cuts[:-1,None]+step*(1+t)).ravel(), (step*k).ravel()


def run():
    print("ell    p_0           p_S          chord         Wronskian")
    out = []
    for order, radius in ((18, 180.), (30, 360.)):
        kw = grid(order)
        vals = []
        for ell in range(8):
            row = coefficients(ell, *kw, radius)
            if order == 30:
                print(f"{ell:2}   "+"   ".join("%12.9g"%z for z in row), flush=True)
            assert row[3] < 3.e-7 and row[0] <= row[1]+1.e-15 <= row[2]+2.e-15
            vals.append(row[:3])
        out.append(np.sum(vals, axis=0))
        print("sum   "+"    ".join("%.10g"%z for z in out[-1]), flush=True)
    diff = abs(out[1]-out[0])
    print("Changes:", *diff)
    p0, ps, top = out[-1]
    print("1/45 - 2 p_S =", 1/45-2*ps)
    print("critical time multiples s/log x:", 1/(45*ps), 1/(45*p0))
    assert .007 < p0 < ps < .009
    assert max(diff) < 1.e-6


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O")
    run()
