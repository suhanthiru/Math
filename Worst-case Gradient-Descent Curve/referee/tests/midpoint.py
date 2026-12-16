"""Exact polynomial checks of both one-update factors used at horizon two."""
from sympy import symbols,together,fraction,expand
import json
from argparse import ArgumentParser
from pathlib import Path


def main():
    ap=ArgumentParser()
    ap.add_argument("--out",type=Path)
    a=ap.parse_args()
    out=[]
    def check(label,expr):
        num,den=fraction(together(expr))
        if expand(num)!=0:
            from sympy import factor
            raise ArithmeticError(label+" "+str(factor(expr)))
        out.append(label)
    k,r,u,v,z,phi,psi,sig=symbols("k r u v z phi psi sigma")
    j=1-k
    h=1+r
    b=j*h
    beta=k/j
    p=1-k*h
    m=r*u+v
    w=m+z
    x=w+u
    d=u-v-beta*m
    B=p*(1-r)-r
    D=p**2+h*(1+p)
    a2=D/p**2
    # u,v normalized gradients, w,z residual positions, phi and psi
    # function values after subtracting half the squared gradient norm.
    A=d*m
    I=phi-psi-v*m-beta*m**2/2
    J=u*w-beta*w*w/2-phi
    K=v*z-beta*z*z/2-psi
    L=psi-beta*z*z/2
    W=z-b*v
    check("nonnegative two-edge sum",A-I-(psi-phi+u*m-beta*m**2/2))
    check("short cycle difference",I+J-K-A-d*z)
    check("two-step balance",p*p-r*r*D-h*B*(p+r))

    check("gradient left",2*phi+u*u-a2*v*v-
           (2*I+2*L+beta*z*z+2*A/p+j*B*d*d/p**2))
    check("gradient right",2*phi+u*u-v*v/r**2-
           (2*I+2*L+beta*z*z+2*(1-r)*A/r-B*m*m/(j*r*r)))
    theta=2*b/p+2*sig/p**2
    eta=2*(p-(1+p)*sig)/p**2
    check("function left",x*x-a2*(2*psi+v*v)-
          (theta*(I+J)+(2*a2-theta)*K+eta*A+
           (W-j*sig*d)**2/(j*p*p)+j*(B-(r-sig)**2)*d*d/(p*p)))
    check("left coefficient",2*a2-theta-2*(p+h-sig)/(p*p))
    check("negative r coefficient",B-r*r-(p-r*(p+h)))
    c=p/j
    Z=(h*h-2*c)*m*m+2*(h*r-c)*m*z+(r*r+beta)*z*z
    check("function right",x*x-(2*psi+v*v)/r**2-
          (2*(I+J)/r+2*(1-r)*K/r**2+Z/r**2))
    check("matrix determinant",(h*h-2*c)*(r*r+beta)-(h*r-c)**2+B/j**2)
    check("pair contraction high step",r*r*x*x-(x-h*u)**2-
         (h**2*(u-k*x)*(x-u)+h*(r-p)*x*(x-u)))
    print(len(out),"endpoint and midpoint identities")
    if a.out:
        a.out.write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
