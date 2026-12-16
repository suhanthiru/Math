"""Generate both three-step dual certificates by exact rational interpolation.

This driver does not read the supplied weights. It solves a small system
at 70 auxiliary parameter pairs per certificate, where no sign inequalities
are required. Then it interpolates polynomial numerators. Verification of
the result is separate (sparse.py and sparse_grid.py). No CAS is needed.
"""
from fractions import Fraction as F
from argparse import ArgumentParser
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
V=range(5)


def solve(rows,rhs):
    n=len(rows)
    assert all(len(x)==n for x in rows)
    a=[[F(y) for y in x]+[F(z)] for x,z in zip(rows,rhs,strict=True)]
    for k in range(n):
        i=next(i for i in range(k,n) if a[i][k])
        a[k],a[i]=a[i],a[k]
        a[k]=[z/a[k][k] for z in a[k]]
        for j in range(n):
            if j==k or not a[j][k]:
                continue
            a[j]=[x-a[j][k]*y for x,y in zip(a[j],a[k],strict=True)]
    return [x[-1] for x in a]


def basis(p,r,option,free_pair=None):
    h=1+r
    b=p+r
    beta=F(1-p,b)
    A=p**3+h*(1+p+p*p)
    a=F(A,p**3)
    v=[A,1,p,p*p,p**3]
    w=[1,1,-r,r*r,-r**3]
    D=(3*p**6*r*(p*p+p+1) if option==2 else 6*p**7*r*(1-r)*(p*p+p+1))
    edges=[(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(0,option),(3,1),(3,4),(4,0),(4,1),(4,2),(4,3)]
    def terms(z):
        x=z[0]
        e=list(z[1:])+[0]
        def at(i):
            return x-h*sum(e[:i]) if i!=4 else 0
        def edge(i,j):
            t=at(i)-at(j)
            u=e[i]-e[j]
            return -(2*e[j]*t+u*u+beta*(t-u)**2)
        t=(p*e[0]-e[1])/F(b)
        return [edge(i,j) for i,j in edges]+[x*x-a*a*e[3]**2-(1-a*a*r**6)*t*t]
    def polar(z,k):
        unit=[int(j==k) for j in V]
        y=[a+b for a,b in zip(unit,z)]
        return [a-b-c for a,b,c in zip(terms(y),terms(unit),terms(z))]
    rows=[[int(i==k)-int(j==k) for i,j in edges]+[0] for k in range(4)]
    rows.extend(polar(v,k) for k in (0,3,4,1))
    rows.extend(polar(w,k) for k in (0,3,4))
    free={(1,0):F(1,3),(4,3):F(1,3)} if option==2 else {(1,0):F(1,6),(4,3):F(2)}
    if free_pair is not None:
        free={(1,0):free_pair[0],(4,3):free_pair[1]}
    for edge,z in free.items():
        rows.append([int(e==edge) for e in edges]+[z])
    lam=solve([row[:-1] for row in rows],[row[-1] for row in rows])
    assert all(sum(u*t for u,t in zip(row,lam))==row[-1] for row in rows)
    values=[F(D)]+[D*x for x in lam]
    assert all(v.denominator==1 for v in values)
    return [-1]+edges,[x.numerator for x in values]


def lagrange(nodes,a):
    """Coefficients in ascending order for the polynomial equal to 1 at a."""
    row=[F(1)]
    for b in nodes:
        if b==a:
            continue
        row=[(x-b*y)/F(a-b) for x,y in zip([0]+row,row+[0])]
    return row


def create(option,free_pair=None):
    P=range(2,12)
    R=range(2,9)
    entries={}
    for p in P:
        for r in R:
            edges,entries[p,r]=basis(p,r,option,free_pair)
    L={p:lagrange(P,p) for p in P}
    T={r:lagrange(R,r) for r in R}
    def coeffs(k):
        tmp={(i,r):sum(L[p][i]*entries[p,r][k] for p in P)
             for i in range(len(P)) for r in R}
        d={}
        for i in range(len(P)):
            for j in range(len(R)):
                v=sum(tmp[i,r]*T[r][j] for r in R)
                assert v.denominator==1
                if v:
                    d[str(i)+","+str(j)]=v.numerator
        return d
    return dict(denominator=coeffs(0),long_from_zero=option,
                weights=[[i,j,coeffs(m)] for m,(i,j) in enumerate(edges[1:],1)])


def main():
    ap=ArgumentParser()
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    weights=[create(t) for t in [2,3]]
    if args.out:
        args.out.write_text(json.dumps(weights,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print("Generated both polynomial tables from 140 rational systems.")


if __name__=="__main__":
    main()
