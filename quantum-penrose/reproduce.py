"""Reproduce the QPI note with Python 3.11+ and the standard library only.

Run python -B reproduce.py [--check]. All output paths are relative to this file.
The reference geometry, cut entropy, and localization model are specified in note.tex.
"""
from __future__ import annotations
import csv
from dataclasses import asdict, dataclass
from io import StringIO
import json
from math import comb, exp, expm1, fsum, isclose, log, log1p, pi, sqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results"


@dataclass(frozen=True)
class Setup:
    x: float = 1.0e7  # R/l_P
    kappa: float = 400.0  # carrier angular frequency times R
    n: float = 1.0  # occupation per physical field
    K: int = 1000  # independent field pairs
    a: float = 0.25  # v/R at leading edge
    b: float = 0.50  # v/R at trailing edge

    @property
    def delta(self):
        return 4 * self.K * self.n * self.kappa / self.x**2  # E/M

    @property
    def budget(self):
        # 4*pi*G*((M+E)^2-M^2)/hbar. No nearly equal squares.
        return 8 * pi * self.K * self.n * self.kappa * (1 + self.delta / 2)

    @property
    def area_cost(self):
        return pi * self.x**2 * self.a * (2 + self.a)

    def validate(self):
        if not (0 < self.a < self.b <= 0.5 and self.n > 0 and self.K >= 1
                and self.kappa > 0 and self.x > 1 and 0 < self.delta < 0.1):
            raise ValueError("Outside the domain of the model checks")
        if self.area_cost <= 2 * self.K * g(self.n):
            raise ValueError("Area estimate is insufficient to certify minimality")


P = Setup()


def require(condition, why):
    if not condition:
        raise AssertionError(why)


def g(t):
    """Bosonic entropy in nats, avoiding cancellation."""
    if t < 0:
        raise ValueError("negative occupation")
    return log1p(t) + t * log1p(1 / t) if t else 0.0


def means(eps, p=P):
    if not -1 < eps < 1:
        raise ValueError("require |epsilon| < 1")
    return (p.n * (1 + eps), p.n * (1 - eps))


def entropy(eps, eta=1.0, p=P):
    if not 0 <= eta <= 1:
        raise ValueError("retained packet fraction outside [0,1]")
    return p.K * fsum(g(eta * t) for t in means(eps, p))


def occupation_check(t, eta, cutoff=120):
    """Direct Fock sum. Split each k-particle input binomially, trace lost mode."""
    q = t / (1 + t)
    weights = [(1 - q) * q**k for k in range(cutoff)]
    out = [fsum(weights[k] * comb(k, j) * eta**j * (1-eta)**(k-j)
                for k in range(j, cutoff)) for j in range(cutoff)]
    require(abs(fsum(out) - 1) < 2e-14, "Fock normalization")
    require(abs(fsum(j * v for j, v in enumerate(out)) - eta * t) < 2e-13,
            "attenuated occupation")
    return -fsum(v * log(v) for v in out if v)


def simpson(fn, a, b, steps=8192):
    require(steps > 0 and steps % 2 == 0, "Simpson grid")
    h = (b-a) / steps
    return h/3 * (fn(a) + fn(b) +
                  fsum((4 if j % 2 else 2) * fn(a+j*h) for j in range(1, steps)))


def unruh(x, gamma=1.0, end=0.0):
    """Frozen Schwarzschild proxy. end = r_end/R. Not a gap coefficient."""
    d = gamma / x**2  # initial inward coordinate offset divided by R
    if not (0 < d < 1 and 0 <= end < 1-d):
        raise ValueError("endpoint must be inside initial radius")
    interval = 2 * (log1p(-end) - log(d) + end - 1 + d)
    # Integrate dv/R = 2*(1-exp(-s)) ds backwards in s = -log(1-r/R).
    quad = simpson(lambda s: -2*expm1(-s), -log1p(-end), -log(d))
    require(abs(quad-interval) < 2e-9, "tortoise integral")
    return {"R_over_lP": x, "gamma": gamma, "end_over_R": end,
            "ln_x": log(x), "Dv_over_R": interval, "quadrature": quad,
            "Dv_over_R_ln_x": interval/log(x)}


def F(u, p=P):
    """CDF of the normalized z^4(1-z)^4 flux, with stable upper tail."""
    z = (u-p.a)/(p.b-p.a)
    if z <= 0:
        return 0.0
    if z >= 1:
        return 1.0
    t = min(z, 1-z)
    low = t**5 * (126+t*(-420+t*(540+t*(-315+70*t))))
    return low if z <= 0.5 else 1-low


def endpoint(x):
    """Frozen Schwarzschild diagnostic, lengths in Planck units."""
    r = (12*x*x)**(1/6)  # Kretschmann scalar = 1
    # Alternative form for a static spherical metric, f=1-x/r.
    fp, fpp = x/r**2, -2*x/r**3
    invariant = fpp**2 + 4*(fp/r)**2 + 4*(x/r**3)**2
    require(isclose(invariant, 1, rel_tol=2e-14), "curvature threshold")
    # A/ell_P^2 = ln x is already too small for low curvature.
    test_r = sqrt(log(x)/(4*pi))
    return {"R_over_lP":x, "r_at_unit_curvature_over_lP":r,
            "A_over_lP2_at_unit_curvature":4*pi*r*r,
            "area_entropy_over_ln_x":pi*r*r/log(x),
            "curvature_at_A_over_lP2_equals_ln_x":12*x*x/test_r**6}


def ray(steps, p=P):
    """Integrate y=(1-r/R)/delta to resolve tiny displacements."""
    p.validate()
    def rhs(u, y):
        return (y + F(u, p))/(2*(1 - p.delta*y))

    h = (p.b - p.a) / steps
    y = 0.0
    trace = []
    for j in range(steps+1):
        u = p.a + j*h
        require(0 <= p.delta*y < 0.5, "lost ray before packet end")
        require(y <= expm1(u-p.a) + 1e-14, "comparison bound")
        if j % max(1, steps//8) == 0:
            trace.append({"u": u, "F": F(u, p), "y": y, "inward_shift_over_R": p.delta*y,
                          "eta": 1-F(u, p), "remaining_nats": entropy(0.2, 1-F(u, p), p)})
        if j == steps:
            break
        k1 = h * rhs(u, y)
        k2 = h * rhs(u+h/2, y+k1/2)
        k3 = h * rhs(u+h/2, y+k2/2)
        k4 = h * rhs(u+h, y+k3)
        y += (k1 + 2*k2 + 2*k3 + k4)/6
    return y, trace


def packet_row(eps, p=P):
    vals = means(eps, p)
    s = entropy(eps, 1, p)
    info = entropy(0, 1, p) - s
    variance = p.K * fsum(t*(1+t) for t in vals)
    require(isclose(fsum(vals), 2*p.n), "energy changed")
    return {"epsilon": eps, "S_per_pair": s/p.K, "I_per_pair": info/p.K,
            "gap_increase": info, "gap": p.budget-s,
            "relative_energy_rms": sqrt(variance)/(2*p.K*p.n)}


def csv_text(rows):
    buf = StringIO(newline="")
    out = csv.DictWriter(buf, fieldnames=list(rows[0]), lineterminator="\n")
    out.writeheader()
    for row in rows:
        out.writerow({k:format(v, ".12g") for k,v in row.items()})
    return buf.getvalue()


def check_saved(path, body):
    """Compare every field, allowing small changes in the platform math library."""
    saved = path.read_text(encoding="utf-8")
    if path.suffix == ".csv":
        old, new = (list(csv.reader(StringIO(s))) for s in (saved, body))
        require(len(old) == len(new) and old[0] == new[0], f"wrong table: {path}")
        for i, (r, s) in enumerate(zip(old[1:], new[1:]), 2):
            require(len(r) == len(s), f"wrong column count: {path}:{i}")
            for key, a, b in zip(old[0], r, s):
                require(isclose(float(a), float(b), rel_tol=2e-11, abs_tol=5e-12),
                        f"mismatch: {path}:{i} {key}")
    else:
        def compare(old, new, key):
            if isinstance(new, dict):
                require(isinstance(old, dict) and old.keys() == new.keys(), key)
                for name, value in new.items():
                    compare(old[name], value, key + "." + name)
            else:
                require(type(old) in (int, float) and
                        isclose(old, new, rel_tol=1e-12, abs_tol=5e-15), key)
        compare(json.loads(saved), json.loads(body), path.name)


def calculate():
    P.validate()
    arrivals = [unruh(10.0**k) for k in (3, 6, 9, 12, 18, 24)]
    for gamma in (0.5, 1, 2):
        for end in (0, 0.01, 0.5):
            slope = (unruh(1e12,gamma,end)["Dv_over_R"]
                     - unruh(1e6,gamma,end)["Dv_over_R"])/log(1e6)
            require(abs(slope-4) < 1e-11, "arrival slope")
    eps_grid = (0, 0.01, 0.05, 0.1, 0.2, 0.4, 0.6, 0.8)
    rows = [packet_row(e) for e in eps_grid]
    fock_error = max(abs(occupation_check(t,eta) - g(t*eta))
                     for e in eps_grid for t in means(e) for eta in (0, .1, .5, .9, 1))
    require(fock_error < 1e-12, "occupation sum")
    for e in eps_grid:
        last = -1
        for j in range(1001):
            eta = j/1000
            s = entropy(e, eta)
            require(s >= last and s >= eta * entropy(e) - 1e-10, "concavity check")
            require(-1e-10 <= entropy(0,eta)-s <= entropy(0)-entropy(e)+1e-10,
                    "information contraction")
            require((1-eta)*P.area_cost + s >= entropy(e)-1e-10, "enclosure check")
            last = s
        require(entropy(e) == entropy(-e), "field interchange")
    require(all(row["gap"] > 0 for row in rows), "numerical QPI test")
    require(abs(packet_row(0.001)["I_per_pair"] / 1e-6 - P.n/(1+P.n)) < 1e-6,
            "small-correlation coefficient")
    y, trace = ray(512)
    y2, _ = ray(1024)
    require(abs(y-y2) < 1e-12, "ray convergence")
    # Linearized (delta=0) reference evaluated by an integrating factor.
    linear = simpson(lambda u: 0.5 * exp((P.b-u)/2)*F(u), P.a, P.b)
    require(0 <= y2-linear < P.delta, "linearized ray")
    require(abs(simpson(lambda z: 630*z**4*(1-z)**4,0,1) - 1) < 1e-13, "flux area")
    require(abs(simpson(lambda z: 630*(2-12*z+12*z*z)**2,0,1) - 504) < 1e-9,
            "envelope derivative norm")
    # Compare the budget to direct evaluation at high decimal precision.
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec = 60
        M = Decimal(str(P.x))/2
        E = 2 * P.K * Decimal(str(P.n))*Decimal(str(P.kappa))/Decimal(str(P.x))
        direct = 4 * Decimal(str(pi)) * ((M+E)**2-M**2)
        require(isclose(float(direct), P.budget, rel_tol=5e-16), "mass normalization")
    summary = {"parameters":asdict(P), "energy_fraction":P.delta,
               "carrier_times_width":P.kappa*(P.b-P.a),
               "negative_frequency_L2_fraction_bound":504/(P.kappa*(P.b-P.a))**4,
               "mass_budget_nats":P.budget, "area_cost_per_solid_angle_fraction":P.area_cost,
               "reference_packet_nats":entropy(0), "test":packet_row(.2),
               "max_fock_error":fock_error, "ray_y_b":y2, "linear_ray_y_b":linear,
               "ray_step_difference":abs(y-y2), "ray_shift_fraction":P.delta*y2}
    return {"unruh.csv":csv_text(arrivals), "packet.csv":csv_text(rows),
            "endpoint.csv":csv_text([endpoint(r["R_over_lP"]) for r in arrivals]),
            "ray.csv":csv_text(trace), "summary.json":json.dumps(summary, indent=2)+"\n"}


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("usage: python -B reproduce.py [--check]")
    check = len(sys.argv) > 1
    data = calculate()
    if not check:
        OUT.mkdir(exist_ok=True)
    for name, body in data.items():
        target = OUT / name
        if check:
            check_saved(target, body)
        else:
            target.write_text(body, encoding="utf-8", newline="\n")
    print(data["summary.json"])
    print("PASS - numerical checks and", "saved outputs verified" if check else "outputs written")


if __name__ == "__main__":
    main()
