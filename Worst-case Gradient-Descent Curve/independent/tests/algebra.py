"""Symbolic checks independent of Lean and of any computer algebra library.

Monomials are sorted tuples. Coefficients are exact rationals. The scalar
identities in the note lift coordinatewise to arbitrary inner products:
all vector terms are bilinear or squared norms, scalar data enter linearly.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")
sys.path.insert(0,str(Path(__file__).resolve().parent))
from stress import transition,I,U,V,zero


class Poly:
    def __init__(self,data):
        self.d={x:c for x,c in data.items() if c}

    def __add__(self,other):
        out=self.d.copy()
        for t,c in pol(other).d.items():
            out[t]=out.get(t,0)+c
        return Poly(out)

    def __neg__(self):
        return Poly({t:-c for t,c in self.d.items()})

    def __sub__(self,other):
        return self+(-pol(other))

    def __rsub__(self,other):
        return pol(other)+(-self)

    def __mul__(self,other):
        out={}
        terms=pol(other).d.items()
        for s,c in self.d.items():
            for t,b in terms:
                k=tuple(sorted(s+t))
                out[k]=out.get(k,0)+c*b
        return Poly(out)

    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        result=pol(1)
        for _ in range(n):
            result=result*self
        return result

    def __eq__(self,other):
        return self.d==pol(other).d

    __radd__=__add__
    __rmul__=__mul__


def pol(x):
    if isinstance(x,Poly):
        return x
    assert type(x) in (Q,int)
    return Poly({():Q(x)})


def symbols(names):
    return tuple(Poly({(v,):Q(1)}) for v in names.split())


def main():
    p,r,c,d,q,z=symbols("p r c d q z")
    x,g,G,v,y,k,f,e,j=symbols("x g G v y k f e j")
    s,w,h,m,F,X,J=symbols("s w h m F X J")
    # Faults in addition, sign, cancellation or variable collection.
    assert (p-q)**2==p*p-2*p*q+q*q
    assert (p-q)**2!=p*p+2*p*q+q*q and p*q!=p**2
    assert 0*p==0 and p+1!=1 and 2*p!=p and 3*p-p==2*p
    assert (1+p)*(1-p)==1-p*p and r!=p
    # All transition equalities with symbolic coefficients and data.
    transition(p,r,None,(x,g,G,v,y,k,f,e),(c,d,j,q,z))
    # The pair identities for three arbitrary jets and an unconstrained step.
    P=(x,g,f)
    Q1=(y,k,e)
    R=(X,G,j)
    assert I(p,r,P,R)==I(p,r,P,Q1)+I(p,r,Q1,R)+2*V(r,P,Q1)*U(p,Q1,R)
    assert I(p,r,P,Q1)+I(p,r,Q1,P)==2*V(r,P,Q1)*U(p,P,Q1)
    assert I(p,r,P,R)!=I(p,r,P,Q1)+I(p,r,Q1,R)-2*V(r,P,Q1)*U(p,Q1,R)
    # The balanced coefficient inequalities after clearing a+t.
    b=p+r
    H=1+r
    a=1+H*s
    c1=a+H*w
    t=r*d
    E=t-1-(1-r)*s
    assert (a-1)*(a+t)-(c1-1)*(a-t)==H*(2*r*s*(d-w)+w*E)
    assert (t-1)*(a+t)-(d-1)*(a-t)==H*d*E
    # Elimination in the two scalar-parameter continuation arguments.
    assert (p+z)*a-(p+r)*(1+(1+z)*s)==(z-r)*(1+(1-p)*s)
    assert (p+z)*(-r)-(p+r)*(-z)==(z-r)*p
    # Final budget when A = T, final scalar identity and the true terminal tests.
    assert 2*H*J-4*b*(a-1)*F+2*(a-a*a)*g*g==2*H*(J-2*b*s*F-s*a*g*g)
    assert 1+(1-p)*s+b*s+H*s*a==a*a
    # Direct interpolation from the two quadratic models. J stands for f(z).
    def D(y0,y1,g1,F0,F1):
        return 2*(F0-F1-g1*(y0-y1))
    B=h-m
    u=g-k-m*(x-y)
    lhs=B*(D(x,y,k,f,e)-m*(x-y)**2)-u*u+(u+B*(X-x))**2
    rhs=B*(D(X,y,k,J,e)-m*(X-y)**2+h*(X-x)**2-D(X,x,g,J,f))
    assert lhs==rhs
    gamma=z
    assert I(1-gamma*m,gamma*h-1,(x,gamma*g,gamma*f),(y,gamma*k,gamma*e))==(
        gamma**2*(B*(D(x,y,k,f,e)-m*(x-y)**2)-u*u))
    # Directed-test counterexample, for all real arguments.
    def outer(u):
        return (u,(1-p)*u+b,(1-p)*u*u*Q(1,2)+b*(u-Q(1,2)))
    assert I(p,r,outer(x),outer(y))==0
    assert I(p,r,zero,outer(x))==0
    assert I(p,r,outer(x),zero)==2*b*b*(x-1)
    print("Symbolic identities verified over the rationals.")
    print("The reversed join sign has a nonzero polynomial residual.")


if __name__=="__main__":
    main()
