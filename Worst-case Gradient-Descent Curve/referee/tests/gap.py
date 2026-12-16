"""Independent arithmetic checks of the one-step proximal scope test."""
import argparse
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
import sympy as s

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def numbers(A,h):
    B=A+h
    C=A+1
    c=A-(A-1)*h
    d=A*A+c
    W=B*B-A*h*h
    Z=2*(h-1)*B*B-C*h**3
    return B,C,c,d,W,Z


def cert(A,h):
    b,C,c,d,W,Z=numbers(A,h)
    return [(h*c/W,W/(b*d),c/d,c*c/(b*d),-h*b*d*Z/(W*W)),
            (h*(h-1)/b,0,(1-h)/C,(h-1)**2/C,h*C*Z/(b*b))]


def symbolic():
    A,h=s.symbols("A h")
    b,C,c,d,W,Z=numbers(A,h)
    r=h-1
    ids=[Z-r*W+c*b,W-h*c-A*b,b*d-c*c-A*W,C*c*c-b*d*r*r+h*Z,
         s.diff(r*b**2/h**3,h)-b*(3*A-(2*A-1)*h)/h**4,
         Z.subs(h,2*A/(2*A-1))-2*A*A/(2*A-1)**3,
         Z.subs(h,2)-2*A**2,
         (1+h/(1-(A-1)/A*h))-b/c, 2+(A-1)*b/c-d/c]
    x,u,v,t=s.symbols("x u v t")
    y=-r*x+h*u
    def bound(x0,w0,q):
        return 2*(x0-w0)*(w0-q)-(A-1)*(w0-q)**2
    direct=bound(y,v,0)
    through=bound(y,v,u)+bound(x,u,0)
    Q=2*(t*h*x*u-r*x*v)-2*b*t*u*u+2*(h+A*t)*u*v-C*v*v
    ids.append(Q-(1-t)*direct-t*through)
    for t0,U,V,T,det in cert(A,h):
        k=h+A*t0
        ids += [2*b*t0*C-k*k-det,
                2*b*t0*U-k*V-t0*h,C*V-k*U+r,t0*h*U-r*V-T,
                C*(T*x*x-Q.subs(t,t0))-((C*(v-V*x)-k*(u-U*x))**2+det*(u-U*x)**2)]
    for i,e in enumerate(ids):
        pol=s.together(e).as_numer_denom()[0]
        assert s.Poly(pol,A,h,x,u,v,t).is_zero,(i,e)
    return len(ids)


def check(beta,h,counts):
    A=1+beta
    b,C,c,d,W,Z=numbers(A,h)
    assert W>0 and d>0 and b>0 and C>0
    if Z<=0:
        assert c>0
        a=1+h/(1-beta/A*h)
        assert a==b/c
        x,tau=-1,c*c/(b*d)
        assert tau==1/(a*(2+beta*a))
    else:
        assert 1<h<=2
        x,tau=1,(h-1)/C
    weights=cert(A,h)
    expected=weights[int(Z>0)][3]
    assert expected==max(w[3] for w in weights)
    def prox(y):
        return min(F(0),(y+tau)/A)
    def cost(u):
        assert u<=0
        return beta*u*u/2-tau*u
    u=prox(x)
    y=x-h*(x-u)
    v=prox(y)
    assert 2*cost(v)==expected
    for j,(t,U,V,T,det) in enumerate(weights):
        if (Z<0 and j==1) or (Z>0 and j==0):
            continue
        assert 0<=t<=1 and det>=0
        assert 2*b*t*U-(h+A*t)*V==t*h and C*V-(h+A*t)*U==1-h
        assert t*h*U+(1-h)*V==T
        if Z!=0:
            assert u==x*U and v==x*V
    counts["first" if Z<0 else "second" if Z>0 else "tie"]+=1


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--out",type=Path)
    arg=ap.parse_args()
    n=symbolic()
    counts=Counter()
    for beta in (F(0),F(1,2**64),F(1,3),F(1,2),F(1),F(2),F(7),F(2**50)):
        A=1+beta
        hmax=2*A/(2*A-1)
        lo,hi=F(1),hmax
        for _ in range(180):
            mid=(lo+hi)/2
            if numbers(A,mid)[-1]>0:
                hi=mid
            else:
                lo=mid
        # Compare to the gradient crossing without any floating roots.
        b,_,c,_,_,_=numbers(A,lo)
        assert (lo-1)*b>c
        for h in sorted({F(j,80) for j in range(161)}|{lo,hi,hmax}):
            check(beta,h,counts)
    # Recheck each switch in its exact algebraic number field, including
    # the two singular (rank-one) dual certificates at equality.
    from independent_algebraic import K
    ties=[]
    for beta in (F(0),F(1,2**64),F(1,3),F(1,2),F(1),F(2),F(7),F(2**50)):
        A=1+beta
        poly=[-2*A*A,2*A*A-4*A,4*A-2,1-A]
        K.reset({"poly":list(map(str,poly)),"low":"1","high":"2"})
        h=K([0,1])
        assert numbers(K(A),h)[-1]==0
        check(K(beta),h,counts)
        b,_,c,_,_,_=numbers(K(A),h)
        assert (h-1)*b>c and h<2*K(A)/(2*K(A)-1)
        ties.append({"beta":str(beta),"degree":K.mod.degree()})
    # The concrete counterexample in the referee report.
    a,b=F(11,3),F(5,3)
    assert 1/(2*a*(2+a/3))==F(27,638)<F(27,350)<F(27,230)==1/(2*b*(2+b/3))
    report={"symbolic_identities":n,"exact_tests":counts,
            "ties":ties,"brackets":8}
    print(report)
    if arg.out:
        arg.out.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n",encoding="utf-8")

if __name__=="__main__":
    main()
