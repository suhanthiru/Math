"""Boundary of the adjacent-pair relaxation.

Reconstruct all candidate data and raw ordered slacks with rational arithmetic.
These are counterexamples to a weakened proof method, NEVER to the conjecture.
Intervals are obtained by exact sign bisection. Symbolic identities use SymPy.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from math import lcm
import json


def plus(x,y):
    return (x[0]+y[0],x[1]+y[1])


def times(c,x):
    return (c*x[0],c*x[1])


def minus(x,y):
    return (x[0]-y[0],x[1]-y[1])


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]


def sq(x):
    return dot(x,x)


def trial(n,k,h):
    r=h-1
    p=1-k*h
    assert n>=3 and 0<r<p<=1
    S=[Q(0)]
    for j in range(n):
        S.append((1+S[-1])/p)
    a=1+h*S[n]
    alpha=p*S[n]/r
    assert 0<alpha<a
    eta=min(Q(1),(a-alpha)/((p+r)*(1+alpha**2)),
            alpha*r*(1-r)/(p*(1+alpha**2)))/2
    assert eta>0
    W=[(h*S[n-i],Q(0)) for i in range(n+1)]
    T=[(Q(1),(-r)**i) for i in range(n+1)]
    q=(-Q(1),alpha)
    W[0]=plus(W[0],times(r*eta,q))
    T[0]=plus(T[0],times(p*eta,q))
    W.append((Q(0),Q(0)))
    T.append((Q(0),Q(0)))
    # Evaluate the original data at L=1, x*=0, f*=0.
    X=[plus(w,t) for w,t in zip(W,T)]
    E=[plus(times(k,w),t) for w,t in zip(W,T)]
    F=[(k*sq(x)+(1-k)*(sq(t)+2*dot(w,t)))/2 for x,w,t in zip(X,W,T)]
    for j in range(n):
        assert minus(X[j],times(h,E[j]))==X[j+1]
    assert all(y==0 for y in X[-1]+E[-1]+(F[-1],))
    g=p**n/(p**n+h*sum(p**i for i in range(n)))
    assert g==1/a
    gamma=max(g,r**n)
    assert sq(X[0])==a*a+1-(p+r)*eta*(2*(a-alpha)-(p+r)*eta*(1+alpha**2))
    margin=sq(E[n])-gamma**2*sq(X[0])
    if margin<=0:
        # A valid candidate for the weaker test must also beat the active
        # branch. The right-hand discrepancy can dominate the gain when
        # the bracket is too wide. Discard the entire bracket and refine.
        return dict(rejected_h=str(h),side="progress" if g>r**n else "quadratic",
                    margin_sign=-1 if margin<0 else 0)
    assert margin>0
    # Clear all denominators once. Use the raw THG expression (in the
    # upper-curvature form), independently of the parametrization.
    c=lcm(*(s.denominator for v in X+E+W+T for s in v),*(v.denominator for v in F))
    def integ(q):
        t=c*q
        assert t.denominator==1
        return t.numerator
    xi,ei,wi,ti=[[(integ(a),integ(b)) for a,b in seq] for seq in [X,E,W,T]]
    fi=[integ(a) for a in F]
    k0,k1=k.numerator,k.denominator
    m=k1-k0
    counts=dict(negative=0,zero=0,positive=0)
    for i in range(n+2):
        for j in range(n+2):
            dx=minus(xi[i],xi[j])
            dg=minus(ei[i],ei[j])
            raw=m*(2*(c*(fi[i]-fi[j])-dot(ei[j],dx))-sq(dg))-k0*sq(minus(dx,dg))
            reduced=dot(minus(ti[i],ti[j]),wi[i])
            assert raw*k1==2*m*m*reduced
            assert (raw<0)==(i==0 and 2<=j<=n)
            counts["negative" if raw<0 else "positive" if raw>0 else "zero"]+=1
    assert counts["negative"]==n-1
    # Compact exact lower bound on the relative excess. Avoid storing large
    # rational matrices. All entries are deterministic given n,k and h.
    excess=margin/(gamma**2*sq(X[0]))
    exp=excess.numerator.bit_length()-excess.denominator.bit_length()-1
    assert Q(2)**exp<excess and excess<=Q(2)**(exp+2)
    return dict(h=str(h),branch="progress" if g>r**n else "quadratic" if g<r**n else "tie",
                relative_squared_excess_greater_than_power_of_two=exp,slacks=counts)


def bracket(n,k,width):
    lo=Q(0)
    hi=(1-k)/(1+k)
    def sign(r):
        p=1-k*(1+r)
        a,b=r.numerator,r.denominator
        if not k:
            return a**n*(b+n*(b+a))-b**(n+1)
        c,d=p.numerator,p.denominator
        e,f=k.numerator,k.denominator
        return a**n*(f*d**n-(f-e)*c**n)-e*c**n*b**n
    while hi-lo>Q(1,2**width):
        mid=(lo+hi)/2
        if sign(mid)==0:
            # Remain strictly on either side of an exactly located tie.
            lo,hi=(lo+mid)/2,(hi+mid)/2
        elif sign(mid)<0:
            lo=mid
        else:
            hi=mid
    assert sign(lo)<0<sign(hi)
    return (1+lo,1+hi)


def formal():
    from sympy import symbols,expand,together,fraction
    verified=[]
    def check(label,x,y=0):
        assert expand(fraction(together(x-y))[0])==0,label
        verified.append(label)
    # Quadratic expressions in vectors can be checked on one coordinate.
    r,p,x,y,u,v,z,w,k,f,g,F,G,S,al,et=symbols('r p x y u v z w k f g F G S al et')
    h=1+r
    b=p+r
    def slack(x,gx,fx,y,gy,fy):
        return 2*(fx-fy-gy*(x-y))-(1-p)*(x-y)**2-((gx-gy)-(1-p)*(x-y))**2/b
    Qf=slack(x,u,f,x-u,v,g)
    Qr=slack(x-u,v,g,x,u,f)
    T=(1+S)/p
    a=1+h*S
    U=p*u-v
    inc=2*b*T*(f-g)+(S*a-r*(T-S))*u**2-T*(1+h*T)*v**2
    rhs=T*((b+a)*Qf+a*Qr+((p-r)*a-r*b)/(p*b)*U**2)
    check("all-horizon history increment",inc,rhs)
    check("history sign threshold",p-r-r*b,p-r*(p+h))
    check("adjacent contraction",p*p*u*u-v*v,p*(Qf+Qr)+(p-r)*U**2/b)
    # Closed one-step certificates, with cleared denominators.
    beta=symbols('beta')
    c=1-beta*r
    B=1+h+beta
    M=h*h-2*c
    m=r*u+v
    d=u-v-beta*m
    A=d*m
    D=v*z-beta*z*z
    C=A+D+d*z
    start=z+v+h*u
    check("one-step progress",
          c*c*start**2-B*B*v**2,
          2*h*c*C+2*(1+beta)*c*(A+D)+c*(c+2*beta*B)*z*z-M*d*d)
    check("one-step oscillation",
          h*h*r*r*start**2-h*h*v*v,
          4*h*r*r*C+2*h*r*(1-r)*(A+D)+M*(h*m+r*z)**2+
          2*r*(r+(2*r+1)*beta)*z*z)
    check("cycle",
          C,u*(m+z)-v*m-beta*((m+z)**2+m**2+z**2)/2)
    check("comparison at h>=1",c-r*B,-M)
    check("comparison at h<=1",c+r*B,h*h)
    check("branch conversion",c/B,(c/(1+beta))/(c/(1+beta)+h))
    check("comparison in curvature coordinates",M.subs(beta,k/(1-k)),
          (r*(1-k*h+h)-(1-k*h))/(1-k))
    check("positive geometric majorant",(1+3*p/5)**3-(1+p+p*p+p**3),
          p*(100+10*p-98*p**2)/125)
    check("test for u", (1+3*p/5)**2-(1+3*p/5)-p,p*(9*p-10)/25)
    check("reduced slack",
          (1-k)*(k*((x+u)**2-(y+v)**2)+(1-k)*(u*u+2*x*u-v*v-2*y*v)
                 -2*(k*y+v)*(x+u-y-v)-k*(x+u-y-v)**2)
          -((k*x+u-k*y-v)-k*(x+u-y-v))**2,2*(1-k)**2*(u-v)*x)
    check("perturbed step",(r+p)-h*(k*r+p),r*(1-k*h-p))
    L=r*h*al/p
    check("discarded slacks",(-p*et)*(L-r*et)+(1+p*et*al-x)*r*et*al,
          r*et*(p*et*(1+al**2)-al*(r+x)))
    check("radius reduction",(x-b*et)**2+(1+b*et*al)**2,
          x*x+1-b*et*(2*(x-al)-b*et*(1+al**2)))
    return verified


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ap=ArgumentParser()
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    identities=formal()
    print("Verified",len(identities),"identities",flush=True)
    rows=[]
    for n in [3,4,5,6,9,12,16]:
        for k in [Q(0),Q(1,8),Q(1,4),Q(1,2),Q(7,8),Q(99,100),1-Q(1,2**16)]:
            bits=104
            rejected=[]
            while True:
                hs=bracket(n,k,bits)
                pair=[trial(n,k,h) for h in hs]
                fails=[t for t in pair if "rejected_h" in t]
                if not fails:
                    break
                rejected.append(dict(bits=bits,failures=fails))
                bits+=64
                assert bits<=1024
            assert [row["branch"] for row in pair]==["progress","quadratic"]
            rows.append(dict(n=n,k=str(k),final_bits=bits,points=pair,
                             rejected_brackets=rejected))
        print("Both sides verified for N =",n,flush=True)
    totals=dict(symbolic=len(identities),intervals=len(rows),trajectories=2*len(rows))
    for key in ["negative","zero","positive"]:
        totals[key]=sum(p["slacks"][key] for x in rows for p in x["points"])
    totals["checks"]=sum(totals[k] for k in ("negative","zero","positive"))
    totals["initial_brackets_refined"]=sum(bool(x["rejected_brackets"]) for x in rows)
    totals["largest_precision"]=max(x["final_bits"] for x in rows)
    print(totals)
    report={"totals":totals,"identities":identities,"bracket_width_at_most":"2^-104","cases":rows}
    if args.out:
        args.out.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
