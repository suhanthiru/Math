"""Independent stationarity conditions forced at the nonsingular switches.

Uses the referee algebraic field arithmetic. The certificate identity itself
is checked by independent_algebraic.py. These tests are necessary conditions
for ANY smooth nonnegative remainder after the raw ordered inequalities.
"""
from pathlib import Path
import argparse
import json
from independent_algebraic import K

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def verify(data):
    K.reset(data["root"])
    n=data["n"]
    h,k,a=[K(data[key]) for key in ("h","kappa","d")]
    p,r,b=1-k*h,h-1,h*(1-k)
    assert 0<r<p<=1 and k>=0
    star=n+1
    I=range(n+2)
    lam=[[K(0) for j in I] for i in I]
    for i,j,y in data["multipliers"]:
        lam[i][j]+=K(y)
    S=[K(0)]
    for i in range(n):
        S.append((1+S[-1])/p)
    assert a==1+h*S[n] and a*r**n==1
    W=[h*S[n-i] for i in range(n+1)]+[K(0)]
    s=[(-r)**i for i in range(n+1)]+[K(0)]
    for i in I:
        assert sum(lam[i])==sum(row[i] for row in lam)
    for i in range(n):
        assert lam[i][star]==0
    # Common translation of the positions with gradients and values fixed.
    assert lam[n][star]==a and sum(lam[star])==a
    assert sum(lam[star][i]*s[i] for i in I)==1
    for i in range(n+1):
        # Variations on each free t_i in the first coordinate.
        first=W[i]*sum(lam[i])-sum(lam[j][i]*W[j] for j in I)
        assert (1-k)*first==(a*b/p**(i+1) if i<n else a*p**(-n)-a**2)
        # The second coordinate gives the row conditions by triangular inversion.
        second=sum(lam[i][j]*(s[i]-s[j]) for j in I)
        assert second*s[i]==(h/r if i<n else 1)
    alpha=p*S[n]/r
    weighted_sum=r*alpha*sum((lam[0][j]*(r+s[j]) for j in range(2,n+1)),K(0))
    reverse=p*sum((lam[j][0]*W[j] for j in range(1,n)),K(0))
    assert weighted_sum==h*(a-alpha)+reverse
    mass=sum(lam[0][2:n+1],K(0))
    assert mass>=(a-alpha)/(r*r*alpha)
    if n>=3:
        assert a>alpha and mass>0
    return dict(n=n,algebraic_degree=K.mod.degree(),row_equations=2*(n+1),
                sign_of_margin=(a-alpha).sign(),
                nonadjacent_successors=[j for j in range(2,n+1) if lam[0][j]>0],
                weight_floor_strict=mass>(a-alpha)/(r*r*alpha))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("base",type=Path)
    ap.add_argument("--out",type=Path)
    a=ap.parse_args()
    cases={}
    for path in sorted((a.base/"results"/"certificates").glob("*.json")):
        data=json.loads(path.read_bytes())
        K.reset(data["root"])
        n=data["n"]
        h,k,d=[K(data[key]) for key in ("h","kappa","d")]
        p,r=1-k*h,h-1
        if 0<r<p and d*r**n==1 and d*p**n==p**n+h*sum(p**i for i in range(n)):
            cases[path.stem]=verify(data)
            print(path.stem,cases[path.stem],flush=True)
    assert cases
    out=dict(cases=cases,totals=dict(switches=len(cases),
            horizon_at_least_three=sum(x["n"]>=3 for x in cases.values()),
            row_equations=sum(x["row_equations"] for x in cases.values())))
    print(out["totals"])
    if a.out:
        a.out.write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
