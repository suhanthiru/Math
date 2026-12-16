"""Local polynomial audit of the human proof, with a second cut-free expansion.

Identities are in commuting indeterminates. Every vector identity here is
bilinear or quadratic, so its scalar expansion tests the coefficient in one
orthonormal coordinate. This file is not a solver and does not infer signs
from numerical tests. See the accompanying report for signs and quantifiers.
"""
from argparse import ArgumentParser
from pathlib import Path
from collections import OrderedDict
import json
import sympy as sp
from sympy import symbols, Rational as Q

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
checks = OrderedDict()


def check(name, a, b=0):
    assert name not in checks
    num, den = sp.fraction(sp.together(a-b))
    z = sp.expand(num)
    if z != 0:
        raise ArithmeticError(f"{name} failed with {sp.factor(z)}")
    checks[name] = dict(indeterminates=len((num+den).free_symbols),rational=bool(den.free_symbols))


def q(x,y,g,w,F,G,p,r):
    dx=x-y
    return 2*(F-G-w*dx)-(1-p)*dx**2-((g-w)-(1-p)*dx)**2/(p+r)


def appendix_zero():
    p,h,k,S,X,G,a = symbols("p h k S X G a")
    check("polynomial denominator",(1-(1-p)*G)+h*G,1+(p+h-1)*G)
    check("printed denominator at nonzero k,p",
          (k-1+1/X)*X,1-(1-k)*X)
    check("polynomial numerator transformation",
          (k-1)*X+1,k*(X+(1-X)/k))
    check("Huber gradient",k*(1+h*S)+(1-k),1+(1-(1-k*h))*S)
    check("Huber recursion",(1+(1+h*S-1)/p+h/p)*p,
          1+h*S+p+h-1)
    check("Huber joins at breakpoint",k*a*a/2+(1-k)*(a*a-a*a/2),a*a/2)
    # X=p^{-N}, a=1+h*S, 1+(1-p)*S=X.
    prev=1+h*(S-(1+(1-p)*S))
    mid=1+h*S
    nxt=1+h*(S+1)/p
    check("odd split strict defect",mid**2-prev*nxt,
          h*(p+h-1)*(1+(1-p)*S)/p)
    check("other end of switch bracket",1-(1-p)*G+(1+p)*G,1+2*p*G)
    check("step bracket missing factor example", (Q(1,4)-1)/Q(1,4)+
          ((1+Q(1,4))/(1-Q(1,4)))**2, -Q(2,9))


def interpolation():
    p,r,P,t,x,y,z,u,v,w,f,g,l = symbols("p r P t x y z u v w f g l")
    b=p+r
    h=1+r
    m=1-p
    A=q(x,y,u,v,f,g,p,r)
    B=q(y,x,v,u,g,f,p,r)
    V=h*(x-y)-(u-v)
    U=(u-v)-m*(x-y)
    check("slack with upper model",A,2*(f-g-v*(x-y))+h*(x-y)**2-2*(x-y)*(u-v)-V**2/b)
    check("directed concatenation",q(x,z,u,w,f,l,p,r),A+q(y,z,v,w,g,l,p,r)+2*V*(v-w-m*(y-z))/b)
    check("opposite edges",A+B,2*V*U/b)
    check("adjacent formula",A.subs(y,x-u),2*(f-g)+(r-1)*u**2-(r*u+v)**2/b)
    Qsi=q(0,x,0,u,0,f,p,r)
    Qis=q(x,0,u,0,f,0,p,r)
    check("initial telescope",h*(p*x**2-(x-u)**2),b*Qsi+2*b*f-r*u**2)
    check("terminal value slack",2*h*f-u**2,h*Qis+m*(h*x-u)**2/b)
    check("terminal distance slack",h**2*x**2-u**2,h*(Qis+Qsi)+(1+2*m/b)*(h*x-u)**2)
    check("upper relaxation",q(x,y,u,v,f,g,p,t)-A,(t-r)*U**2/((p+t)*b))
    check("lower relaxation",q(x,y,u,v,f,g,P,r)-A,(P-p)*V**2/((P+r)*b))
    check("gradient contraction",p**2*u**2-v**2,
          p*(A+B).subs(y,x-u)+(p-r)*(p*u-v)**2/b)
    S,fw,gw,G,X = symbols("S fw gw G X")
    a=1+h*S
    check("terminal factor",1+(1-p)*S+b*S+h*S*a,a*a)
    H=lambda j: 2*(p+j)*fw-j*gw-S*(1+(1+j)*S)*G**2
    check("left transfer",(p+t)*H(r)-(p+r)*H(t),
          (t-r)*(p*gw-(1+(1-p)*S)*S*G**2))
    check("loss prefix",p**2*(X/p)*((S+1)/p)-X*S,X)
    e,Y,R=symbols("e Y R")
    check("retained terminal discrepancy",x*x-e*e-(x-e)**2,2*(x*e-e**2))
    check("history obstruction",h*R**2-h*(1+(1-p)*S)*Y**2-b*h*S*Y**2-S*a*h*h*Y**2,
          h*(R**2-a**2*Y**2))


def weights():
    p,r,S,t,v,w = symbols("p r S t v w")
    b=p+r
    h=1+r
    K=b/(2*h)
    a=1+h*S
    ap=1+h*(1+S)/p
    tp=t/r
    T=(t*t-1)/h
    check("a recurrence",p*ap,a+b)
    check("prefix turnover",p*(r*ap-a),r*b-(p-r)*a)
    check("T recurrence",r*r*(tp*tp-1)/h,T+1-r)
    check("auxiliary strictly positive factor",2*r*S-(a-t),t-1-(1-r)*S)
    check("B difference",(a-1)*(a+t)-(a+h*w-1)*(a-t),h*(2*t*S-w*(a-t)))
    check("B positive split",2*t*S-w*(a-t),2*r*S*(tp-w)+w*(t-1-(1-r)*S))
    check("D difference",(t-1)*(a+t)-(tp-1)*(a-t),h*tp*(t-1-(1-r)*S))
    def four(a,t,v):
        return (1+t)/v,(a-1)/v,K*v*(a-1),K*v*(t-1)
    A,C,B,D=four(a,t,v)
    A1,C1,B1,D1=four(ap,tp,v*(a-t)/(a+t))
    check("products S",A*B-C*D,b*S)
    check("products T",2*A*D,b*T)
    check("link at j+1",p*C1-r*A1,A+C)
    check("link at 1",p*(h/p)-r*(1+1/r),0)
    check("backward link",B-D,p*B1+r*D1)
    check("end link",B-D,K*v*(a-t))
    check("last gradient coefficient",S-(a*a-1)/h,-S*a)


def history():
    p,r,A,C,B,D,x,y,f,g,Z = symbols("p r A C B D x y f g Z")
    b=p+r
    S=(A*B-C*D)/b
    T=2*A*D/b
    V,U=r*x+y,p*x-y
    zj=Z+A*V
    wj=Z+r*A*x-C*y
    check("W minus Z",wj-zj,-(A+C)*y)
    check("W increment",wj-(Z-(p*C-r*A)*x),C*U)
    plus=(B-D)*zj*y
    minus=(p*B+r*D)*Z*x
    M=B*Z*U+D*wj*V
    check("cross telescope",M+plus-minus,A*D*(r*r*x*x-y*y)+b*S*y*V)
    adj=2*(f-g)+(r-1)*x*x-V*V/b
    check("single step of history",b*S*adj+2*(M+plus-minus)/b,
          2*b*S*(f-g)+((b*(r-1)-r*r)*S+r*r*T)*x*x+(S-T)*y*y)
    w=S-(p*S-1)
    check("successive diagonals",(b*(r-1)-r*r)*S+r*r*T,
          -r*w-((p*S-1)-(r*r*T-1+r)))
    # A separate all-index argument. Use the letters of the report for the
    # near and far coefficients rather than the running sums in the proof.
    a0,c0,bk,dk,a1,c1,b1,d1=symbols("a0 c0 bk dk a1 c1 b1 d1")
    far=(a0+r*a1)*(-bk+p*b1)+(-c0+p*c1)*(dk+r*d1)
    check("unrestricted far coefficient",far.subs({c0:p*c1-r*a1-a0,bk:p*b1+r*d1+dk}),0)
    check("adjacent missing and reverse terms",r*A*B-r*C*D,r*b*S)
    check("all adjacent mixed terms",-2*r*S+2*(r*A*B-r*C*D)/b,0)
    diag=p*A*b1-r*C*d1-C*D+p*r*c1*d1
    check("independent interior diagonal",
          diag.subs({b1:(B-D-r*d1)/p,c1:(A+C+r*a1)/p}),
          b*S-A*D+r*r*a1*d1)
    check("independent first diagonal",p*r*(r*a1/p)*d1,r*r*a1*d1)
    check("independent last diagonal",-C*D,(b*S-A*D).subs(B,D))
    S0,T0=symbols("S0 T0")
    check("independent gradient total",
          S0-T0+(b*(r-1)-r*r)*(S0+1)/p+T0+1-r,
          -r*((S0+1)/p-S0))

def geometry():
    k,S,h,z,s,D,x,y,u,v,tau,beta,a,e,U,r,T,P,R,c = symbols(
        "k S h z s D x y u v tau beta a e U r T P R c")
    A=1+k*(a-1)
    check("pair model relation",(A*(1+beta)-1-beta*a).subs(k,beta/(1+beta)))
    check("pair lower slack",q(e+y,0,e,0,x,0,1-k,0),2*x-e*e-k*y*y/(1-k))
    check("pair upper slack",q(0,e+y,0,e,0,x,1-k,0),e*e+2*e*y-2*x-k*y*y/(1-k))
    check("terminal budget",A*(y+e)**2+(a-A)*(x+e**2)+(a-1)*a*e**2,
          A*y**2+2*A*e*y+(a-A)*x+a**2*e**2)
    check("square comparison",(1+beta*a)*z**2+a*(2*s*z-beta*z**2)+a*a*s**2,(z+a*s)**2)
    f=tau+(z+a*s-tau)*k
    check("region gradient",f.subs(tau,s-k*z/(1-k)),A*s)
    check("region next position",z+a*s-h*A*s,z+(a*(1-h*k)-h*(1-k))*s)
    check("region value",((z+s)**2-(1-k)*(z+s-tau)**2).subs(tau,s-k*z/(1-k)),
          s**2+2*s*z-k*z**2/(1-k))
    s0=(R-z)/a
    f2=s0*s0+2*s0*z-beta*z*z
    den=2*a-1+beta*a*a
    zg=(a-1)*R/den
    check("gap maximization",f2+(den/a**2)*(z-zg)**2,R**2*(1+beta)/den)
    check("gap maximizer in cap",(s0-beta*z).subs(z,zg),R*(1+beta)/den)
    check("double horizon",(a+(a-1)*A).subs(k,beta/(1+beta)),den/(1+beta))
    dp=2+beta*a
    zp=R/dp
    check("proximal gap",s0*z-beta*z**2/2+(dp/(2*a))*(z-zp)**2,R**2/(2*a*dp))
    check("proximal maximizer in cap",(s0-beta*z).subs(z,zp),R/(a*dp))
    check("envelope lower",e*(u-y)+beta*(u-y)**2/2+(x-u)**2/2-
          (e**2/2+e*(x-y-e)+beta/(1+beta)*(x-y-e)**2/2),
          ((1+beta)*(u-y)-(x-y-e))**2/(2*(1+beta)))
    check("prox value outside",(beta*u**2/2+tau*u+(x-u)**2/2).subs(u,(x-tau)/(1+beta)),
          x*x/2-(x-tau)**2/(2*(1+beta)))
    # The four-point combination contains no function values.
    p=symbols("p")
    v1,u1=r*e+s,p*e-s
    v2,u2=r*u+v,p*u-v
    f,g,j,l=symbols("f g j l")
    q4=(q(x,y-h*u,h*e,h*v,f,l,p,r)+q(x-h*e,y,h*s,h*u,g,j,p,r)
        -q(x,y,h*e,h*u,f,j,p,r)-q(x-h*e,y-h*u,h*s,h*v,g,l,p,r))
    # h is the true upper bound 1+r in this identity.
    check("four-point orientation",((p+r)*q4-2*h*h*v1*u2).subs(h,1+r))
    check("mode recurrence",r*s+T-p*v1,-(p*s-T+r*u1))
    check("mode inverse initial",v1+u1,(p+r)*e)
    check("mode inverse next",p*v1-r*u1,(p+r)*s)
    check("radius and branch mixture",R**2-((R**2-z**2)*c**2+P**2*z**2)/c**2,
          z**2*(1-P**2/c**2))
    # Per-coordinate checks in the last two appendices.
    J=x**2-2*f-(x-e)**2/(1-k)
    check("primitive signed Q",f-e*x+e**2/2+k*(e-x)**2/(2*(1-k)),-J/2)
    check("primitive single step",(1-k*h)*x*x-(x-h*e)**2-(1-k)*h*J,
          h*(2*(1-k)*f-(h-1)*e*e))
    check("primitive terminal terms",x*x+2*S*f+k*S*J+k*S*(e-x)**2/(1-k),
          (1+k*S)*x*x+2*(1-k)*S*f)
    check("primitive comparison",z+(1+S)*s-h*(1+k*S)*s,z+(1+((1-k*h)*S-h))*s)
    # d is the first-mode final position, u a gradient at query x.
    d=symbols("d")
    check("extension lower interpolation",
          u*u/2+z*(x-u)-(z*x-z*z/2),(u-z)**2/2)
    check("extension upper interpolation",
          d*y+(x-y)**2/2-(u*x-u*u/2+(d-u)*y),(x-y-u)**2/2)
    check("extension separation",d*y+(x-y)**2/2-z*x+z*z/2,(x-y-z)**2/2+(d-z)*y)
    check("mixed sampled data",d*y+u**2/2+z*(x-y-u)+(v-z)**2/2,
          z*x+v**2/2-v*z+(z-u)**2/2+(d-z)*y)
    check("one added affine piece",f-u*u/2+u*(y-(x-u))-d*y,f-u*x+u*u/2-(d-u)*y)
    check("gradient diameter ball",((v-(y+x/2))**2-x*x/4),(v-y)**2-(v-y)*x)


def main():
    ap=ArgumentParser()
    ap.add_argument("--out",type=Path)
    a=ap.parse_args()
    for test in (appendix_zero,interpolation,weights,history,geometry):
        k=len(checks)
        test()
        print(test.__name__,len(checks)-k)
    print(len(checks),"rational identities checked")
    if a.out:
        a.out.write_text(json.dumps(checks,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
