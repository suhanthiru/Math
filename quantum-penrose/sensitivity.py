"""Independent checks for the same state. Run python -B sensitivity.py [--check]."""
from decimal import Decimal as D, localcontext
from math import comb, sqrt
import sys
from reproduce import (F, OUT, P, check_saved, csv_text, entropy, packet_row, require, simpson)


def decimal_gain():
    # Reference calculation using geometric occupation probabilities, not g().
    # Sum the negative logarithm of each weight against that weight analytically
    # after truncation. H = -sum_j p0 q^j (ln p0 + j ln q).
    def H(t):
        q = t/(1+t)
        p = 1-q
        a, b = p.ln(), q.ln()
        return -sum(p*q**j*(a+j*b) for j in range(400))

    with localcontext() as ctx:
        ctx.prec = 65
        d = 2*H(D(1))-H(D("1.2"))-H(D("0.8"))
        require(abs(float(d)-packet_row(.2)["I_per_pair"]) < 1e-14, "decimal gain")
        return d


def bsplit_check():
    # Explicit amplitude polynomial of |i,j>_(+,-) in the A,B basis.
    # Independent decimal arithmetic avoids cancellation at high occupation.
    with localcontext() as ctx:
        ctx.prec = 60
        v, w = D('1.2'), D('0.8')
        a, b = v/(1+v), w/(1+w)
        nmax = 52
        hist = [D(0)]*(nmax+1)
        cov = D(0)
        for N in range(nmax+1):
            den = D(2)**N
            for i in range(N+1):
                j = N-i
                weight = (1-a)*(1-b)*a**i*b**j
                # Coefficients for (x+1)^i (x-1)^j
                vec = []
                for k in range(N+1):
                    c = sum(comb(i,l)*comb(j,k-l)*(-1)**(j-k+l)
                            for l in range(max(0,k-j),min(i,k)+1))
                    vec.append(c*(D(comb(N,i))/(den*comb(N,k))).sqrt())
                    hist[k] += weight*vec[-1]**2
                require(abs(sum(t*t for t in vec)-1) < D("1e-54"), "basis normalization")
                cov += weight*sum(vec[k+1]*vec[k]*D((k+1)*(N-k)).sqrt()
                                  for k in range(N))
        # Number conservation removes off-diagonal entries of each marginal.
        tail = 1-sum(hist)
        err = max(abs(p-D(2)**(-k-1)) for k,p in enumerate(hist))
        require(0 <= tail < D("1e-12") and err < D("1e-12"), "thermal marginal")
        require(abs(cov-D(".2")) < D("1e-11"), "coherence")
        return float(tail), float(err), float(cov)


def enclosure(c, d, steps):
    """Axisymmetric r/R = 1+c+d*cos(theta) in the v=r-R portion of the slice."""
    require(0 < c-d and c+d < 1 and d >= 0, "graph outside the inner slice")
    def area(t):
        r = 1+c+d*t
        f = 1-(1+P.delta*F(c+d*t))/r
        return r*r*sqrt(1+(2-f)*d**2*(1-t*t)/r**2)
    def avg(fn):
        return simpson(fn, -1, 1, steps)/2
    p = min(1, max(0, (c+d-P.a)/(2*d))) if d else float(c >= P.a)
    area_excess = avg(area)-1
    eta = avg(lambda t: 1-F(c+d*t))
    require(eta+1e-12 >= 1-p, "graph capture fraction")
    require(area_excess+1e-12 >= p*P.a*(2+P.a), "angular projection")
    require(entropy(.2, eta)+1e-10 >= (1-p)*entropy(.2), "graph entropy bound")
    return {"c":c, "d":d, "p":p, "eta":eta, "area_ratio_minus_one":area_excess,
            "area_lower_bound":p*P.a*(2+P.a), "retained_nats":entropy(.2,eta)}


def leakage():
    # Equal passive attenuation is a diagnostic for the entropy calculation.
    # It does not claim a solution of backreaction for a changed pulse.
    rows = []
    last = -1
    for q in (0, .01, .25, .5, .75, .9, .99, 1):
        gain = entropy(0,q)-entropy(.2,q)
        require(last <= gain and 0 <= gain <= entropy(0)-entropy(.2), "monotone gain")
        last = gain
        for j in range(1001):
            p = j/1000
            require(entropy(.2,q*(1-p))+1e-10 >= (1-p)*entropy(.2,q), "loss margin")
        rows.append({"q":q, "total_gain_nats":gain, "gain_per_pair":gain/P.K,
                     "second_order_per_pair":q*P.n/(1+q*P.n)*.2**2})
    return rows


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("usage: python -B sensitivity.py [--check]")
    print("Independent gap per pair", decimal_gain())
    print("Fock cutoff tail, marginal error, coherence", bsplit_check())
    shapes = [(.15, .07), (.25, .12), (.375, .2), (.45, .38), (.35, .05),
              (.6, .05), (.375, 0)]
    graphs = []
    for c,d in shapes:
        fine, coarse = enclosure(c,d,4096), enclosure(c,d,2048)
        require(all(abs(fine[k]-coarse[k]) < 1e-9 for k in fine), "shape convergence")
        graphs.append(fine)
    if "--check" not in sys.argv:
        OUT.mkdir(exist_ok=True)
    for name,rows in (("enclosures.csv",graphs), ("transmission.csv",leakage())):
        path = OUT/name
        if "--check" in sys.argv:
            check_saved(path, csv_text(rows))
        else:
            path.write_text(csv_text(rows), encoding="utf-8", newline="\n")
    print("PASS - explicit mode rotation, nonspherical enclosures, partial capture")


if __name__ == "__main__":
    main()
