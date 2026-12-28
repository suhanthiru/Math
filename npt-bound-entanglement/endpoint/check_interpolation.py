"""Exact coefficient checks for adaptive-interval.md."""
from fractions import Fraction as F
def test():
    assert __debug__
    for i in range(5):
        p,l,a,b,h=[int(i==j) for j in range(5)]
        delta=2*p-l
        K=F(l-h,2)
        E=8*p-4*a+2*b-h-delta
        w=2*p+l-a
        # Coefficients of t, t^2, t^3 in the two sides of (2).
        assert (2*p+l-a,b-p-2*l,l-h)==(w,-2*w-K+F(E,2),2*K)
        # Coefficients in the three-copy bound used at each endpoint.
        assert p-l*F(1,2)==F(delta,2)
    T=F(399,1000)
    lam=lambda t:T*(1-2*t)*(1-t)/(t*(1-2*T)*(1-T))
    assert lam(T)==1 and lam(F(1,2))==0
    # Each factor of t^2*(1-lam(t))/(1-t)^3 is increasing on [T,1/2].
    t=F(1,2)
    assert 1-t*t*(1-lam(t))/(34*(1-t)**3)==F(16,17)
    print('identity (2) passed on five formal basis vectors, fraction at 1/2',F(16,17))
    t=F('0.4999999');eps=F(113,4565000000)
    k=(1-t)**3-max(16*t**4*eps/(1-2*t),t**3)
    assert k>F('1.5e-7')
    print('four-site transfer at',t,'k',k,'k u',k*(1-2*t))
if __name__=='__main__':test()
