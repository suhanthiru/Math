"""Independent exact cross-check of the saved LP and suspicious SDP data.

Only standard-library modules and the raw rational verifier are used. This
file does not call the solver or either candidate-generation procedure.
"""
import csv
from fractions import Fraction as Q
import json
from math import lcm
from pathlib import Path

from rational_check import verify, integer_residual, require

BASE = Path("results")
NUM = BASE / "numerical"


def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))


def check_lp(obj):
    n, h, k = obj["n"], Q(obj["h"]), Q(obj["kappa"])
    d = (h-1)**(-n)
    bound = Q(obj['bound_sq'])
    require(bound*d*d == 1, "LP objective")
    weights = [[i,j,str(Q(value)/bound)] for (i,j),value in
               zip(obj["edges"],obj["exact_multipliers"],strict=True)]
    cert = dict(n=n,h=str(h),kappa=str(k),d=str(d),branch="tie",weights=weights)
    report = verify(cert)
    require(report["rank"] == 1, "LP rank")
    lam = {(i,j):Q(w) for i,j,w in weights}
    den = lcm((d*d).denominator, *(w.denominator for w in lam.values()))
    factor = (k.denominator-k.numerator)*h.denominator**2*den
    matrix = integer_residual(n,h,k,d,lam)
    # The raw rank-one factor has x0 coefficient one.
    require(Q(matrix[0][0],factor)*bound == Q(obj["square_coefficient"]),
            "LP squared term")
    print(f"LP N={n}, h={h}, k={k}: exact objective, multipliers and square")


def dot(u,v):
    return sum(a*b for a,b in zip(u,v,strict=True))


def add(x,u,a=1):
    return [t+a*v for t,v in zip(x,u,strict=True)]


def psd(G):
    """Exact bordered Schur test with symmetric diagonal pivoting."""
    M = [row[:] for row in G]
    while M:
        n = len(M)
        j = max(range(n),key=lambda i:M[i][i])
        if M[j][j] <= 0:
            return all(v == 0 for row in M for v in row)
        keep = [i for i in range(n) if i != j]
        M = [[M[a][b]-M[a][j]*M[j][b]/M[j][j] for b in keep] for a in keep]
    return True


def rerun(row, cert):
    """Return to unscaled x, g, f first. Expand *raw* directed inequalities."""
    n,h,k = int(row["n"]),Q(row["h_rational"]),Q(row["k_rational"])
    require((n,h,k)==(cert["n"],Q(cert["h"]),Q(cert["kappa"])), "chosen inputs")
    out = read(NUM/("rerun_"+row["index"]+".json"))
    require(out["info"]["model"]=="scaled", "coordinates")
    mat = out["G"]
    m = n+2
    G = [[(Q(mat[i][j])+Q(mat[j][i]))/2 for j in range(m)] for i in range(m)]
    E = [[Q(a==b) for b in range(m)] for a in range(m)]
    c = max(abs(1-h),abs(1-k*h))
    scales = [c**i for i in range(n+1)]
    X,F,D = [E[0]],[],[]
    def inner(u,v):
        return dot(u,[dot(w,v) for w in G])
    for i,t in enumerate(scales):
        y = [a*t for a in E[i+1]]
        g = add(X[i],y,k-1)
        v = Q(out["values"][i])*t*t
        f = (1-k)*(v+k*inner(y,y)/2)+inner(g,g)/2
        X.append(add(X[i],g,-h))
        D.append(g)
        F.append(f)
    X[-1] = [Q(0)]*m
    D.append([Q(0)]*m)
    F.append(Q(0))
    # Precompute dot products so evaluation uses a different expansion than
    # solver_audit.py, which keeps the scaled interpolation representation.
    def cross(U,V):
        W = [[dot(g,v) for g in G] for v in V]
        return [[dot(u,v) for v in W] for u in U]
    xx,gg,gx = cross(X,X),cross(D,D),cross(D,X)
    def raw(i,j):
        dx = xx[i][i]+xx[j][j]-2*xx[i][j]
        dg = gg[i][i]+gg[j][j]-2*gg[i][j]
        both = gx[i][i]+gx[j][j]-gx[i][j]-gx[j][i]
        return 2*(F[i]-F[j]-gx[j][i]+gx[j][j])-k*dx-(dg-2*k*both+k*k*dx)/(1-k)
    def scaled(i,j):
        return raw(i,j)/((1-k)*scales[min(i,j)]**2)
    sl,i,j = min((scaled(i,j),i,j) for i in range(m) for j in range(m) if i!=j)
    require(sl == Q(cert["slack_as_fraction"]) and [i,j]==cert["min_pair"], "slack")
    require(raw(i,j)<0 and not cert["feasible"], "the trial data violate no pair")
    require(Q(cert["radius_slack"])==1-xx[0][0], "radius")
    require(cert["psd"]==psd(G), "PSD diagnosis")
    p = 1-h*k
    rate = max(p**n/(1+h*(1-k)*sum(p**u for u in range(n))),abs(1-h)**n)
    require((gg[n][n]>rate**2) == cert["exceeds"], "objective check")
    print(f"SDP row {row['index']}: raw Q({i},{j}) < 0, PSD = {cert['psd']}")


def main():
    lp = read(BASE/"recovered.json")
    require(len(lp)==3, "LP count")
    for record in lp:
        check_lp(record)
    with (NUM/"full_CLARABEL_scaled.csv").open(encoding="utf-8-sig",newline="") as fp:
        grid = list(csv.DictReader(fp))
    require(len(grid)==678, "grid")
    top = sorted(grid,key=lambda x:float(x["rel_err"]),reverse=True)[:5]
    candidates = read(NUM/"audit.json")
    require([c["index"] for c in candidates]==[r["index"] for r in top], "top five")
    for row, check in zip(top,candidates,strict=True):
        rerun(row, check)
    print("All archived LP certificates and five rejection reasons confirmed.")


if __name__=="__main__":
    main()
