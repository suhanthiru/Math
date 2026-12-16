"""Exact necessary inequalities from an edge-rooted square and contact counts."""
from fractions import Fraction as F
import hashlib
import itertools
import json
from pathlib import Path
from math import comb

HERE = Path(__file__).resolve().parent
DIGEST = "6e9fa21bd3e4f19dda3a64719bdd1daa4887284d018557f03e890980d3221d66"


def demand(ok, what):
    if not ok:
        raise ValueError(what)


def witness():
    data = (HERE / "witness_16_16.json").read_bytes()
    demand(hashlib.sha256(data).hexdigest() == DIGEST,"digest")
    w = json.loads(data)
    demand((w["d1"],w["d2"],w["n"],w["s"],w["Q"],w["ZQ"])==(16,16,5,"1/2",40,64),"metadata")
    N = F(w['Nnum'],2**w['ZQ'])
    demand(N==F(23911799493357,2**39) and N>43, "mass")
    return w


def evaluate(w,deg):
    total = w["Nnum"]
    den = 2**w["Q"]
    mu = [0]*(deg+1)
    stars = [total,0,0,0]
    for k,row,z in w["atoms"]:
        demand(k in (2,3,4) and len(row)==comb(k,2) and z>=0, "atom")
        edges = list(itertools.combinations(range(k),2))
        G = [[den]*k for _ in range(k)]
        for (x,y),t in zip(edges,row):
            G[x][y] = G[y][x] = t
        stars[k-1] += z*sum(line.count(den//2)==k-1 for line in G)
        if k>=3:
            for (x,y),t in zip(edges,row):
                a = [G[x][v]-G[y][v] for v in range(k) if v not in (x,y)]
                u = z*(a[0]**2 if k==3 else 2*a[0]*a[1])
                for j in range(deg+1):
                    mu[j] += u
                    u *= t
    return [F(m,total*den**(j+2)) for j,m in enumerate(mu)], [F(m,total) for m in stars]


def form(mu,pol,n):
    return [[sum(a*mu[i+j+k] for k,a in enumerate(pol)) for j in range(n+1)] for i in range(n+1)]


def pivots(A):
    A = [r[:] for r in A]
    for i in range(len(A)):
        pivot = A[i][i]
        yield pivot
        if not pivot:
            raise ValueError("singular")
        for j in range(i+1,len(A)):
            a = A[j][i]/pivot
            for k in range(i+1,len(A)):
                A[j][k] -= a*A[i][k]


def check(mu,star):
    for h,n in [([1],3),([1,-1,-2],2)]:
        piv = list(pivots(form(mu,h,n)))
        demand(all(x>0 for x in piv),"degree 6 obstruction")
        print("PD for",h,"size",n+1)
    # (1-2t) t^4 (3+4t)^2 = 9t^4 + 6t^5 - 32t^6 - 32t^7.
    cut = 9*mu[4]+6*mu[5]-32*mu[6]-32*mu[7]
    contact = 6*star[3]-48*star[2]+156*star[1]
    demand(F(-242329,10**8) < cut < F(-242328,10**8), "degree 7 separation")
    demand(contact == F(-427590799118092,7970599831119), "contact cut")
    print("degree 7",cut)
    print("contact",contact)


if __name__=='__main__':
    check(*evaluate(witness(),7))

