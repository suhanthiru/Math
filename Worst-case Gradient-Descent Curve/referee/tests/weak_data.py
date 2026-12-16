"""Adversarial checks in rational arithmetic, with two deliberate weakenings.

The trajectories below with omitted edges are NOT THG counterexamples.
The input matrix is Gram(x0,e0,...,eN); the final index N+1 denotes *.
Only Python's standard library is used.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import permutations
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def det(A):
    if len(A)==1:
        return A[0][0]
    return sum((-1)**j*a*det([b[:j]+b[j+1:] for b in A[1:]])
               for j,a in enumerate(A[0]) if a)


def verify(d):
    n,h,k = d["n"],Q(d["h"]),Q(d["k"])
    c=d["denominator"]
    f=[Q(a,c) for a in d["values"]]+[Q(0)]
    B=d["gram"]
    m=n+2
    assert type(c) is int and c>0 and len(f)==len(B)==m
    assert all(len(row)==m and all(type(x) is int for x in row) for row in B)
    assert 0<k<1 and 0<h<2 and n>=2 and 0<B[0][0]<=c
    assert all(B[i][j]==B[j][i] for i in range(m) for j in range(m))
    minors=[det([row[:l] for row in B[:l]]) for l in range(1,m+1)]
    assert min(minors)>0
    basis=[[Q(int(i==j)) for i in range(m)] for j in range(m)]
    z=[Q(0)]*m
    g=basis[1:]+[z]
    x=[basis[0]]
    for i in range(n):
        x.append([a-h*b for a,b in zip(x[-1],g[i],strict=True)])
    x.append(z)
    def dot(u,v):
        return sum(a*b*B[i][j] for i,a in enumerate(u) if a
                   for j,b in enumerate(v) if b)/c
    def sub(u,v):
        return [a-b for a,b in zip(u,v,strict=True)]
    keep={}
    rest={}
    for i,j in permutations(range(m),2):
        dx,dg=sub(x[i],x[j]),sub(g[i],g[j])
        residual=sub(dx,dg)
        s=2*(f[i]-f[j]-dot(g[j],dx))-dot(dg,dg)-k/(1-k)*dot(residual,residual)
        full_center_or_adjacent=max(i,j)==n+1 or abs(i-j)==1
        if full_center_or_adjacent or (d["mode"]=="endpoints" and {i,j}!={0,n}):
            keep[i,j]=s
        else:
            rest[i,j]=s
    assert min(keep.values())>0
    assert min(rest.values())<0
    p=1-k*h
    slow=k/(k-1+p**(-n))
    osc=abs(1-h)**n
    rate=max(slow,osc)
    actual_sq=Q(B[-1][-1],c)
    assert actual_sq>rate**2
    return dict(leading_minors_of_integer_gram=minors,
                gamma=str(rate),excess=str(actual_sq-rate**2),
                retained_count=len(keep),min_retained=str(min(keep.values())),
                omitted={f"{i},{j}":str(t) for (i,j),t in rest.items()},
                worst_omitted_pair_sum=str(min(rest[i,j]+rest[j,i] for (i,j) in rest)))


def reconstruct(data):
    """Numerical suggestions in, integer certificates out. No acceptance tolerance."""
    found=[]
    for trial in data:
        if (trial["n"]!=3 or Q(trial["k"])<=0 or trial["co"] or trial["margin"]<1e-9):
            continue
        for c in [1000,2000,2500,4000,5000,8000,10000,20000,50000,10**5,10**6,10**7]:
            d={s:trial[s] for s in ["n","h","k","mode"]}
            d.update(denominator=c,values=[round(c*a) for a in trial["values"]],
                     gram=[[round(c*x) for x in row] for row in trial["gram"]])
            try:
                r=verify(d)
            except AssertionError:
                continue
            found.append({"data":d,"checked":r})
            break
    assert found
    return found


def plane():
    """Check the small, rank-two table from the report, from scratch."""
    X=[(262,0),(121,-117),(97,-18),(34,-27),(0,0)]
    x=[tuple(Q(a,2) for a in v) for v in X]
    g=[(47,39),(8,-33),(21,3),(15,-7),(0,0)]
    f=[3663,1593,699,141,0]
    def sub(a,b):
        return tuple(w-v for w,v in zip(a,b,strict=True))
    def dot(a,b):
        return sum(w*v for w,v in zip(a,b,strict=True))
    k,h=Q(1,8),Q(3,2)
    assert dot(x[0],x[0])==131**2
    assert all(sub(x[i],x[i+1])==tuple(h*z for z in g[i]) for i in range(3))
    def slack(i,j):
        u,v=sub(x[i],x[j]),sub(g[i],g[j])
        w=sub(u,v)
        a=2*(f[i]-f[j]-dot(g[j],u))-dot(v,v)-k/(1-k)*dot(w,w)
        if i!=j and (max(i,j)==4 or abs(i-j)==1):
            assert a>0
        return 28*a
    matrix=[[slack(i,j) for j in range(5)] for i in range(5)]
    assert matrix==[[0,6,-3449,-12277,66380],[4962,0,19,-4813,43298],
        [-89,2539,0,22,22943],[13259,-10609,22,0,39],[916,94,179,3819,0]]
    rate=max(k/(k-1+(1-k*h)**-3),abs(1-h)**3)
    assert rate==Q(2197,17389)
    margin=dot(g[3],g[3])-131**2*rate**2
    assert margin*17389**2==18516705>0
    print("Plane, 28 times slack",[[int(a) for a in row] for row in matrix])
    print("Exact squared excess",margin)


def extension():
    k,h,R=Q(1,4),Q(8,5),Q(1)
    p,r=1-k*h,h-1
    assert p==r==Q(3,5)
    gamma=max(p/(p+h),r)
    a=1/gamma
    beta=k/(1-k)
    s,z=Q(21,44),Q(9,44)
    assert z+a*s==R and beta*z<=s and z>=0
    twice=s*s+2*s*z-beta*z*z
    assert twice==Q(9,22)>p*p==Q(9,25)
    # No such pair. For any x and normalized gradient u the right side
    # equals h^2*<u-k x,x-u> >= 0 when p=r, and 2*gap <= ||x1||^2.
    assert h*h*k==1-p*p and h*(1+k)==2
    # Conversely retaining the OLD a outside the switch fails for the quadratic.
    assert (1+h/p)*r>1
    # Replacing the true objective by a weakly convex one with only a stationary
    # point breaks the final inference. F(x)=-x^2/2, p=2, h=1, x0=1.
    assert Q(2)>Q(1)/(1+Q(1,2))
    # A negative first entry is a signed algebraic term, not an attainable norm.
    k,h=Q(3,4),Q(3,2)
    assert k/(k-1+1/(1-k*h))<0 and abs(1-h)>0


def main():
    ap=ArgumentParser()
    ap.add_argument("certificate",type=Path)
    ap.add_argument("--reconstruct",type=Path)
    a=ap.parse_args()
    if a.reconstruct:
        cases=reconstruct(json.loads(a.reconstruct.read_bytes()))
        a.certificate.write_text(json.dumps(cases,indent=2)+"\n",encoding="utf-8")
    plane()
    extension()
    cases=json.loads(a.certificate.read_bytes())
    assert cases
    for r in cases:
        d=r["data"]
        s=verify(d)
        assert s==r["checked"]
        print(d["mode"],d["h"],d["k"],d["denominator"],s["min_retained"],s["excess"],
              s["worst_omitted_pair_sum"])
    print("All omissions produce infeasible THG data. Domain guards passed.")


if __name__=="__main__":
    main()
