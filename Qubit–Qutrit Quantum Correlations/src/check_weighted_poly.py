"""Second check from the Schur determinant. SymPy and Arb."""
import sympy as m
from flint import ctx,arb
from math import comb

def test(c):
    if not c:raise AssertionError()

def verify():
    x,y,d,u,v=m.symbols('x y d u v')
    s=u+v
    # x,y are the two slacks in reciprocal weights.
    D=(x*(1-u)+d*v)*(y*(1-v)+d*u)-(1-d)**2*u*v
    test(m.expand(D-(1-s)*(x*y+d*(x*u+y*v))-(x*y+d*(x+y)+2*d-1)*u*v)==0)
    s,t=m.symbols('s t')
    U=m.Rational('3.137234')-m.Rational('1.213252')*s
    d=1/U
    P=x*(y+d*s)
    Q=y*(x+d*s)
    C=m.cancel(U*((x*y+d*(x+y)+2*d-1)*s**2+(1-s)*(P+Q)))
    W=m.cancel(4*U**2*(1-s)**2*P*Q-C**2)
    a=m.Rational('0.987044')
    b=m.Rational('0.851821')
    fix={x:1/a-1,y:1/b-1}
    test(2/(a+3*b/(1+2*b))<m.Rational('1.03507'))
    mid=m.Rational('0.551864')
    L=[0,m.Rational(1,4),mid,m.Rational(3,4),1]
    for i,pol in enumerate([C,W,W,C]):
        n=[3,6,6,3][i]
        f=pol.subs(fix).subs(s,(L[i]+L[i+1]*t)/(1+t))
        g=m.Poly(m.cancel(f*(1+t)**n),t)
        vals=[g.nth(k)/comb(n,k) for k in range(n+1)]
        test(g.degree()<=n and min(vals)>0)
        print('transformed polynomial',i+1,'minimum times 1e9 floored',m.floor(min(vals)*10**9))
    ctx.prec=192
    def T(s):return s.sqrt().atanh()/s.sqrt()
    def J(s):return (T(s)-1)/s
    def inv(s):return s+1/J(s)
    def deriv(s):return 1-((1/(1-s)-T(s))/(2*s)-J(s))/(s*J(s)**2)
    r=arb('0.551864')
    for t0 in (0,1):
        test(inv(r)+(t0-r)*deriv(r)<arb(3137234-1213252*t0)/10**6)
    lo=arb('0.58328962322689499')
    hi=arb('0.58328962322689500')
    for z,c in [(lo,-1),(hi,1)]:
        test(c*((2-z)/(1-z)-(2+z)*T(z))>0)
    r=lo.union(hi)
    test(arb('1.072692540342435')<2/((2-r)*T(r))<arb('1.072692540342437'))
    lo=arb('0.48454181689666263')
    hi=arb('0.48454181689666264')
    for z,c in [(lo,1),(hi,-1)]:
        test(c*(inv(z)-2+z*deriv(z))>0)
    r=lo.union(hi)
    test(arb('0.790675521305348')<1/(1+r*(inv(r)-2))<arb('0.790675521305350'))
    print('independent Arb verification of brackets and tangent')
if __name__=='__main__':verify()
