"""Check the two-variable scalar certificate for arbitrary priors.
Standard library path interpolates the cleared polynomial on an integer grid.
Option --independent uses a direct symbolic expansion and Arb for the coefficient.
"""
from fractions import Fraction as Q
from math import comb
import argparse
def polynomial(x,s):
    A=1-(1+x)*s/2;B=1-s/2;V=1-s/4;R=1+s/2
    w=(1-x)/4
    L=A+(w*s)**2
    M=2+w*s*(2-s);J=2*s+w*s*s
    Z=x*s*(1-A*B*(Q(1,2)-Q(4,5)*s))
    return Q(8,3)*(R*A*B*L)**2+Q(13,4)*R*V*A*B*L**2*Z+(V*L*Z)**2-Q(1,3)*(2*M**2+x*J**2)*(A*B*V)**2

def interpolate(v):
    # Values at 0,1,...,k. Expand the forward differences in the falling basis.
    q=[Q(1)];out=[Q(0)]*len(v)
    for j in range(len(v)):
        for i,c in enumerate(q):out[i]+=c*v[0]
        q=[(a-j*b)/(j+1) for a,b in zip([Q(0)]+q,q+[Q(0)])]
        v=[b-a for a,b in zip(v,v[1:])]
    return out

def homogenize(v):
    return [sum(v[i]*comb(len(v)-1-i,j-i) for i in range(j+1)) for j in range(len(v))]

def tensor(V,action):
    return list(zip(*(action(q) for q in zip(*(action(v) for v in V)))))

def verify():
    # Degrees <= (8,14) from the expression above.
    G=[[polynomial(Q(x),Q(s)) for s in range(15)] for x in range(9)]
    P=tensor(G,interpolate)
    if any(P[0]) or any(r[0] for r in P):raise ArithmeticError('lost boundary factor')
    T=tensor([list(r[1:]) for r in P[1:]],homogenize)
    co=[v for row in T for v in row]
    if min(co)<0:raise ArithmeticError('negative coefficient')
    print('coefficients',len(co),'positive',sum(v>0 for v in co),'least positive',min(v for v in co if v))
    print('row sums',*[str(sum(r)) for r in T])
    return T

def independent(T):
    from sympy import symbols,Poly,expand,Rational
    from flint import ctx,arb
    x,s,a,b=symbols('x s a b')
    t=x*s
    den=(2-(1+x)*s)*(2-s)/4
    D=(1-s/4)
    prod=1-(1+x)*s/2+(1-x)**2*s*s/16
    R=1+s/2
    change=t*(1-den*(Rational(1,2)-Rational(4,5)*s))
    first=(Rational(8,3)*(R*den)**2+Rational(13,4)*R*D*den*change+(D*change)**2)*prod**2
    second=(2*(2+s*(2-s)*(1-x)/4)**2+x*s**2*(2+s*(1-x)/4)**2)*(den*D)**2/3
    P=Poly(expand((first-second)/t),x,s)
    if P.degree_list()!=(7,13):raise ArithmeticError(P.degree_list())
    r=sum(c*a**i*(1+a)**(7-i)*b**j*(1+b)**(13-j) for (i,j),c in P.terms())
    L=Poly(r,a,b)
    for i,row in enumerate(T):
        for j,c in enumerate(row):
            if L.nth(i,j)!=c:raise ArithmeticError('coefficient mismatch')
    print('independent symbolic expansion agrees')
    old=ctx.prec
    try:
        for prec in [192,256]:
            ctx.prec=prec
            def h(t):return arb(2).log()-t*t.atanh()-(1-t*t).log()/2
            K=4*h(1/arb(2).sqrt())-(arb(8)/3).sqrt()*(4*h(arb(1)/2)-2*arb(2).log())
            J=arb(13)/60-3*arb(2).log()/10
            if not arb('0.25663355')<K<arb('0.25663356') or not J>0:
                raise ArithmeticError('constants')
            print('Arb',prec,'K',K,'J',J)
    finally:ctx.prec=old

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--independent',action='store_true')
    p.add_argument('--table',action='store_true')
    a=p.parse_args()
    T=verify()
    if a.table:
        for r in T:print(*r)
    if a.independent:independent(T)
