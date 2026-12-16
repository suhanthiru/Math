"""Audit the recorded solver diagnostics, restricted LP ranks and Appendix B.

Read only archived data. All Gram tests and coefficient equations are exact.
Floating-point arithmetic is used only to reproduce reported decimal diagnostics.
"""
import argparse
import csv
from pathlib import Path
import json
import gzip
from fractions import Fraction
from independent_grid import Matrix, Q, rat, target
from independent_algebraic import probes

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def dyadic(a):
    return Q(*a.as_integer_ratio())


def saveq(x):
    return str(x)


def load(p):
    return json.loads(p.read_bytes())


def raw_coeff(n,h,k,v):
    x,g = [v[0]],v[1:]+[Q(0)]
    for j in range(n):
        x.append(x[-1]-h*g[j])
    x.append(Q(0))
    return [[-2*g[j]*(x[i]-x[j]) - (g[i]-g[j])**2
             - k/(1-k)*(x[i]-g[i]-x[j]+g[j])**2
             for j in range(n+2)] for i in range(n+2)], x[n]-g[n]


def lp_reconstruct(rec):
    n,h,k = rec["n"],rat(rec["h"]),rat(rec["kappa"])
    m=n+2
    edges=[(i,j) for i in range(m) for j in range(m)
           if i!=j and not (i<n and j==m-1)]
    assert edges==[tuple(e) for e in rec["edges"]]
    # Unknowns are signed multipliers, the terminal square and the bound.
    # Equate coefficients of sum lambda Qij + alpha square - B*x0^2 = -gN^2.
    rows=[]
    for j in range(n+1):
        rows.append([2*((a==j)-(b==j)) for a,b in edges]+[0,0,0])
    for v in probes(m):
        Z,t = raw_coeff(n,h,k,v)
        rows.append([Z[a][b] for a,b in edges]+[t*t,-v[0]**2,-v[-1]**2])
    cols=len(edges)+2
    M=Matrix(rows)
    reduced,rank=M.rref()
    assert rank==cols==rec["rank"]==rec["unknowns"]
    assert [reduced[i,j] for i in range(cols) for j in range(cols)]==[
        int(i==j) for i in range(cols) for j in range(cols)]
    ans=[reduced[i,cols] for i in range(cols)]
    assert min(ans)>0 and ans==list(map(rat,rec["exact_multipliers"]+
                                         [rec["square_coefficient"],rec["bound_sq"]]))
    gamma,a,b=target(n,h,k)
    assert a==b and ans[-1]==gamma**2
    return {"n":n,"h":str(h),"k":str(k),"rank":rank,"solution":list(map(saveq,ans))}


def scaled_record(z,rec):
    """Direct inner products in the scaled basis. Never use solver-reported slacks."""
    n,h,k=rec["n"],rat(rec["h"]),rat(rec["kappa"])
    m=n+2
    M=Matrix([[dyadic(x) for x in row] for row in z["G"]])
    M=(M+M.transpose())*Q(1,2)
    psd=all(t>=0 for t in (-M).charpoly())
    c=max(abs(1-h),abs(1-k*h))
    assert c>0
    X,Y=Matrix(m,m),Matrix(m,m)
    X[0,0]=1
    for i in range(n+1):
        Y[i,i+1]=c**i
        if i<n:
            for j in range(m):
                X[i+1,j]=(1-h)*X[i,j]+(1-k)*h*Y[i,j]
    U=X-Y
    E=X-Y*(1-k)
    UE=U*M*Y.transpose()
    GG=E*M*E.transpose()
    YY=Y*M*Y.transpose()
    zval=[dyadic(v)*c**(2*i) for i,v in enumerate(z["values"])]+[Q(0)]
    vals=[(1-k)*(zval[i]+k*YY[i,i]/2)+GG[i,i]/2 for i in range(m)]
    assert len(zval)==m
    EG=E*M*X.transpose()
    vals_raw=[]
    vals_scaled=[]
    for i in range(m):
        for j in range(m):
            if i==j:
                continue
            raw=(2*(vals[i]-vals[j]-EG[j,i]+EG[j,j])
                 -(GG[i,i]-2*GG[i,j]+GG[j,j])
                 -k*(1-k)*(YY[i,i]-2*YY[i,j]+YY[j,j]))
            alt=2*(zval[i]-zval[j]-UE[j,i]+UE[j,j])
            assert raw==(1-k)*alt
            vals_raw.append((raw,i,j))
            vals_scaled.append((alt/c**(2*min(i,j)),i,j))
    a,i,j=min(vals_scaled)
    r,ir,jr=min(vals_raw)
    radius=1-M[0,0]
    bad=sum(t<0 for t,i,j in vals_raw)
    excess=GG[n,n]/target(n,h,k)[0]**2-1
    assert a==rat(rec["slack_as_fraction"]) and [i,j]==rec["min_pair"]
    assert radius==rat(rec["radius_slack"]) and psd==rec["psd"]
    assert r<0 and a<0 and bad>0 and not rec["feasible"] and (excess>0)==rec["exceeds"]
    return dict(row=int(rec["index"]),negative_pairs=bad,psd=psd,positive_excess=bool(excess>0),
                squared_radius_ok=bool(radius>=0),min_raw_at=[ir,jr],raw_min=str(r),
                min_scaled_at=[i,j],scaled_min=str(a),radius_slack=str(radius),
                relative_excess=str(excess))


def schedule(r):
    h=list(map(rat,r["steps"]))
    k=rat(r["kappa"])
    n=len(h)
    A=[Q(1)]
    for b in h:
        assert b>=0 and 1-k*b>0
        A.append(A[-1]/(1-k*b))
    s=sum(z*b for z,b in zip(A[1:],h,strict=True))
    assert s==Q(19,2) and A[-1]==1+k*s
    weights=[(i,j,rat(w)) for i,j,w in r["weights"]]
    squares=[(rat(w),list(map(rat,z))) for w,z in r["squares"]]
    assert all(w>0 and 0<=i<=n and 0<=j<=n and i!=j for i,j,w in weights)
    assert all(w>0 and len(z)==n+1 for w,z in squares)
    for j in range(n+1):
        expected=(1-k)*(h[j]*A[j+1] if j<n else -s)
        assert sum(w*((i==j)-(l==j)) for i,l,w in weights)==expected
    # Direct Gram matrix coefficients in raw x0,e0,...,eN units.
    m=n+2
    X,E=Matrix(n+1,m),Matrix(n+1,m)
    for i in range(n+1):
        X[i,0]=1
        E[i,i+1]=1
        for j in range(i):
            X[i,j+1]=-h[j]
    def row(M,i):
        return Matrix([[M[i,j] for j in range(m)]])
    def sp(v,w):
        return (v.transpose()*w+w.transpose()*v)*Q(1,2)
    def sq(v):
        return sp(v,v)
    T=sq(row(X,0))-sq(row(X,n))*A[-1]-sq(row(E,n))*(s*(s+1))
    for j in range(n):
        Xj,Ej=row(X,j),row(E,j)
        T-=(sq(Xj)-sq(Xj-Ej)*(1/(1-k)))*((1-k)*A[j+1]*h[j])
    for i,j,w in weights:
        dx,dg=row(X,i)-row(X,j),row(E,i)-row(E,j)
        qi=sp(row(E,j),dx)*(-2)-sq(dg)-sq(dx-dg)*(k/(1-k))
        T-=qi*w
    U=Matrix(m,m)
    for w,z in squares:
        U+=sq(Matrix([[Q(0)]+z]))*w
    assert U==T and U.rank()==2
    return dict(rank=U.rank(),sigma=str(s),edges=len(weights),squares=len(squares))


def audit(base):
    results=base/"results"
    num=results/"numerical"
    with (num/"full_CLARABEL_scaled.csv").open(encoding="utf-8-sig",newline="") as f:
        runs=list(csv.DictReader(f))
    certs=list(map(json.loads,gzip.open(results/"grid.jsonl.gz","rt")))
    assert len(runs)==len(certs)==678
    gaps=[]
    target_errors=[]
    for i,(run,cert) in enumerate(zip(runs,certs,strict=True)):
        assert int(run["index"])==i
        n,h,k=int(run["n"]),rat(run["h_rational"]),rat(run["k_rational"])
        assert (n,h,k)==(cert["n"],rat(cert["h"]),rat(cert["kappa"]))
        optimum=target(n,h,k)[0]**2
        val=dyadic(float(run["primal_sq"]))
        qtarget=dyadic(float(run["target_sq"]))
        gaps.append((val/optimum-1,i))
        target_errors.append(abs(qtarget/optimum-1))
    top=sorted(gaps,reverse=True)[:5]
    checks=load(num/"audit.json")
    assert [i for _,i in top]==[int(z["index"]) for z in checks]
    out=dict(worst_rows=[i for _,i in top],
             maximum_apparent_excess_vs_exact=float(Fraction(str(top[0][0]))),
             maximum_relative_rounding_in_target=float(Fraction(str(max(target_errors)))),
             redone=[scaled_record(load(num/("rerun_"+r["index"]+".json")),r) for r in checks],
             lp=[lp_reconstruct(r) for r in load(results/"recovered.json")],
             primitive=schedule(load(results/"primitive.json")))
    return out


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("base",type=Path)
    ap.add_argument("--out",type=Path)
    a=ap.parse_args()
    report=audit(a.base)
    print(report["worst_rows"],report["maximum_apparent_excess_vs_exact"],
          report["maximum_relative_rounding_in_target"])
    print([(z["row"],z["negative_pairs"],z["psd"],z["squared_radius_ok"]) for z in report["redone"]])
    print(report["lp"],report["primitive"])
    if a.out:
        a.out.write_text(json.dumps(report,sort_keys=True,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
