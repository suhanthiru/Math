"""Four small polynomials and three tangent-line tests over Q.
No floating point or external dependencies. All constants are in nats.
"""
from fractions import Fraction as F
from math import comb

def need(cond,where):
    if not cond: raise ArithmeticError(where)

def tt(s):
    t=sum(s**k/(2*k+1) for k in range(112))
    T=t+s**112/(225*(1-s))
    return t,T,(1/(1-s)-T)/(2*s),(1/(1-s)-t)/(2*s)

def extrema():
    a=F('0.58328962322689499')
    b=F('0.58328962322689500')
    v,V,d,D=tt(a)
    w,W,e,E=tt(b)
    need((2-a)*D-v<0 and (2-b)*e-W>0,'symmetric extremum')
    need(2/((2-a)*W)>F('1.072692540342435') and
         2/((2-b)*v)<F('1.072692540342437'),'symmetric ratio')
    a=F('0.48454181689666263')
    b=F('0.48454181689666264')
    v,V,d,D=tt(a)
    w,W,e,E=tt(b)
    need(2*a-2+2*a/(V-1)-a*a*D/(v-1)**2>0 and
         2*b-2+2*b/(w-1)-b*b*e/(W-1)**2<0,'one-sided extremum')
    lo=1/(1+b*(b+b/(v-1)-2))
    hi=1/(1+a*(a+a/(W-1)-2))
    need(lo>F('0.790675521305348') and hi<F('0.790675521305350'),'one-sided coefficient')
    print('sharp unrestricted coefficients verified')

def tangent(s):
    v,V,d,D=tt(s)
    hi=s+s/(v-1)
    slope=1+1/(V-1)-s*D/(v-1)**2
    Slope=1+1/(v-1)-s*d/(V-1)**2
    line=lambda x:(3137234-1213252*x)/F(10**6)
    need(hi-s*slope<line(0) and hi+(1-s)*Slope<line(1),'tangent endpoints')
    return line

def bernstein(f,a,b,n):
    # Expand on the interval by Lagrange interpolation on the unit grid.
    p=[F(0)]*(n+1)
    for i in range(n+1):
        y=f(a+(b-a)*i/n)
        l=[y]
        for j in range(n+1):
            if j==i:continue
            l=[(n*x-j*z)/(i-j) for x,z in zip([F(0)]+l,l+[F(0)])]
        p=[x+y for x,y in zip(p,l)]
    return [sum(p[i]*comb(k,i)/comb(n,i) for i in range(k+1)) for k in range(n+1)]

def weight():
    ell=F('0.551864')
    U=tangent(ell)
    a,b=F('0.987044'),F('0.851821')
    x,y=1/a-1,1/b-1
    def C(s):return (x*y*((1-s)**2+1)-s*s)*U(s)+(x+y+2*s)*s
    def P(s):return 4*(1-s)**2*x*y*(x*U(s)+s)*(y*U(s)+s)-C(s)**2
    quarters=[(C,0,F(1,4),3),(P,F(1,4),ell,6),(P,ell,F(3,4),6),(C,F(3,4),1,3)]
    for i,(f,l,h,n) in enumerate(quarters):
        t=min(bernstein(f,F(l),F(h),n))
        need(t>0,'Bernstein')
        print('box',i+1,'minimum times 1e9 floored',t*10**9//1)
    bound=2/(1+a-(1-b)/(1+2*b))
    need(bound<F('1.03507'),'qutrit ratio')
    print('qutrit upper bound',bound)
if __name__=='__main__':
    extrema()
    weight()
