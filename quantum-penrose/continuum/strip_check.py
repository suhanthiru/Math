"""Spatial strip coefficient. See 150-strip-determinant.md and 151-strip-check.md.

Compute by two Fredholm discretizations, with no external state data. Bounds for
omitted outer integral tails are analytic. The inner quadrature and floating
point errors are tested by refinement and are NOT interval-certified.
"""
import argparse
import math
import os

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np
from numpy import pi
from scipy.integrate import quad
from scipy.linalg import eigvalsh, svdvals
from scipy.special import k0, roots_legendre


def grid(a, b, n):
    nodes, weights = roots_legendre(n)
    return a + (b - a) * (nodes + 1) / 2, weights * ((b - a) / 2)


def log_integral(spectrum, count, cutoff):
    r, weights = grid(0.0, cutoff, count)
    j = first = peak = 0.0
    for y, weight in zip(r, weights):
        squares = spectrum(y) ** 2
        peak = max(peak, float(squares.max()))
        if peak >= 1 or not np.all(np.isfinite(squares)):
            raise ArithmeticError("Invalid angular spectrum in Fredholm quadrature")
        a = weight / (2 * np.cosh(y) ** 2)
        first += a * squares.sum()
        j -= a * np.log1p(-squares).sum()
    return np.array([j, first, peak])


def rapidity(length, step, count, cutoff):
    # M_+ and M_- in note 150. Exact Cholesky of the unweighted Cauchy
    # matrix avoids losing small positive eigenvalues to subtraction.
    half = int(np.arccosh(45 / length) / step)
    t = np.arange(-half, half + 1) * step
    delta = (t[:, None] - t[None, :]) / 2
    prod = np.cumprod(
        np.hstack([np.ones((len(t), 1)), np.tanh(delta[:, :-1])]), axis=1
    )
    chol = np.tril(prod / np.cosh(delta))
    e = np.exp(-length * np.cosh(t)) * step / (2 * pi)

    def spectrum(y):
        phase = np.exp(2j * y * t / pi)
        block = np.cosh(y) * ((chol.T * (e * phase)) @ chol)
        return svdvals(block, check_finite=False)

    return log_integral(spectrum, count, cutoff)


def momentum(length, step, bound, count, cutoff):
    # Real reflected momentum kernel in (150.2). FFT approximates
    # step*K_{i(p+p')}(length)/pi. No Cauchy factorization is used.
    maxn = int(bound / step)
    p = np.arange(-maxn, 1 + maxn)
    size = 2048
    assert size > 4 * maxn
    t = np.fft.fftfreq(size, step / (2 * pi))
    fourier = np.fft.fft(np.exp(-length * np.cosh(t))).real / size
    hankel = fourier[p[:, None] + p[None, :]]

    def spectrum(y):
        d = np.sqrt(np.cosh(y) / np.cosh(pi * step * p + y))
        block = hankel * (d[:, None] * d[None, :])
        return eigvalsh(block, check_finite=False)

    return log_integral(spectrum, count, cutoff)


def first_moments(r):
    # l^0 and l^1 integrals over the first trace, including du/dr.
    m0 = (1 + 16 * (r / pi) ** 2) / (16 * math.cosh(2 * r))
    ratio = r / math.sinh(2 * r) if r else 0.5
    m1 = ratio * (1 + 4 * (r / pi) ** 2) / (3 * pi**2)
    return m0, m1


def tail_caps(cutoff, low, high):
    # Bounds on omitted regions of the exact integral, not rounding estimates.
    # F[j] = integral_cutoff^infty r^j exp(-2r) dr.
    f = [math.exp(-2 * cutoff) / 2]
    for j in range(1, 5):
        f.append(f[0] * cutoff**j + j * f[-1] / 2)
    a = 1 + math.log(4)
    t0 = (f[0] + 16 * f[2] / pi**2) / 8
    t1 = 2 * (a * f[1] + 2 * f[2] + 4 * (a * f[3] + 2 * f[4]) / pi**2)
    t1 /= 3 * pi**2 * (1 - math.exp(-4 * cutoff))
    tail_r = t0 + t1
    b = math.exp(high)
    c = 1 + math.log(8) + 2 * cutoff
    tail_high = c / 8 * math.sqrt(pi / (4 * b)) * (b / 2 + 0.25) * math.exp(-2 * b)
    h = -low
    # Integral_0^exp(-h) l(c+ln(1/l))(1+ln(1/l)) dl / 8.
    tail_low = math.exp(-2 * h) / 16 * (
        h * h + h + 0.5 + (c + 1) * (h + 0.5) + c
    )
    return tail_r, tail_low, tail_high


def integrate(step, count, cutoff, outer, low, high=2.5):
    x, w = grid(low, high, outer)
    values = np.array([rapidity(math.exp(z), step, count, cutoff) for z in x])
    kappa, first = (w * np.exp(2 * x)) @ values[:, :2]
    angle_peak = values[:, 2].max()
    return kappa, first, angle_peak, sum(tail_caps(cutoff, low, high))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    first_exact = quad(lambda x: first_moments(x)[1], 0, 40, epsabs=1e-14)[0]
    print(f"Integrated first trace = {first_exact:.13f} vs 1/32")
    residuals = []
    print(" l          j_r<7           j_p<7           abs change      K0(2l)/8")
    for length in (4., 1., .1, .01, .001):
        direct = rapidity(length, .20, 35, 7.)
        reflected = momentum(length, .095, 12., 35, 7.)
        err = np.max(np.abs(direct[:2] - reflected[:2]))
        residuals.append(err)
        print(f"{length:6.3f}  {direct[0]:.12f}  {reflected[0]:.12f}"
              f"  {err:.3g}   {k0(2*length)/8:.12f}")
    configs = [(.28, 34, 7., 48, -8.), (.20, 46, 9., 60, -9.5)]
    if args.full:
        configs += [(.155, 56, 10., 76, -10.), (.12, 68, 11., 84, -10.5)]
    print("step    rmax   kappa           kappa/(2pi)    first          tail cap     min angle gap")
    rows = []
    for cfg in configs:
        kappa, first, peak, tail = integrate(*cfg)
        print(f"{cfg[0]:.3f}  {cfg[2]:4.1f}  {kappa:.11f}   {kappa/(2*pi):.11f}"
              f"   {first:.11f}  {tail:.3g}     {1-peak:.3g}", flush=True)
        rows.append((kappa, first, tail))
    print(f"Estimated K_D = {-rows[-1][0]/48:.10f}")
    print("Tail caps exclude quadrature and floating point errors.")
    if args.check:
        assert abs(first_exact - 1 / 32) < 3e-14
        assert max(residuals) < 2e-10
        for estimate, first, cap in rows:
            assert 0.0347 < estimate < 0.03485
            assert abs(first - 1 / 32) < cap + 2e-8
        assert abs(rows[-1][0] - 0.0347784) < (2e-7 if args.full else 1.5e-6)
        assert abs(rows[-1][0] - rows[-2][0]) < (3e-7 if args.full else 2e-5)
        print("PASS")


if __name__ == "__main__":
    main()
