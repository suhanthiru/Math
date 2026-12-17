"""Exact one-variable tangent certificate and its qutrit consequences.

No numerical library. Decimal strings and endpoint tests are rational.
"""
from fractions import Fraction as Q
from math import isqrt

def root(q, d=10**30):
    assert q > 0
    n = isqrt((q.numerator*d**2)//q.denominator)
    return Q(n,d), Q(n+1,d)

def tangent(s, N=128):
    # Use separate series for J and J' to avoid dependency near t=0.
    J = sum(s**j/(2*j+3) for j in range(N))
    J1 = sum(j*s**(j-1)/(2*j+3) for j in range(1,N))
    Jhi = J+s**N/((2*N+3)*(1-s))
    J1hi = J1+s**(N-1)/(2*(1-s))
    w0 = root(s+1/Jhi-1)[0]
    w1 = root(s+1/J-1)[1]
    assert w1 > w0 > 1
    a,b = (w0-1)/(w0+1), (w1-1)/(w1+1)
    c,d = (J1/Jhi**2-1)/(w1*(w1+1)**2), (J1hi/J**2-1)/(w0*(w0+1)**2)
    assert 0<c<d
    return a/(1-s),b/(1-s),a-d*(1-s),b-c*(1-s),d

def main():
    l,r = Q(".57213524426136"), Q(".57213524426137")
    p,q = tangent(l),tangent(r)
    assert p[2]>0 and q[3]<0
    assert q[0]>Q(".21359317481777") and q[4]<Q(".21359317481778")
    print("unique optimizer",float(l),float(r))
    print("kappa",float(q[0]),float(q[4]))
    print("D signs",float(p[2]),float(q[3]))
    # Check the rounded versions using the short rational series.
    assert tangent(Q(".57213"),64)[2]>0
    v = tangent(Q(".57214"),64)
    assert v[3]<0 and v[0]>Q(".213593") and v[4]<Q(".213596")
    print("short tangent bound OK")
    k=Q(".21359317481778")
    C=root(Q(8,3))[1]
    assert (C-1)/(1-C*k)<Q(".973")
    assert 2/C-1-k>2*Q(".005575")
    assert k/(3-2*k)<Q(".08302")
    t=1/(root(Q(3))[0]-root(2*k)[1])**2
    assert t<Q(".859796") and k*t/(1+k*t)<Q(".155154")
    assert 2-root(Q(3))[1]-k>2*Q(".027178")
    print("qutrit variance and skew thresholds <=",float(t),float(k*t/(1+k*t)))
    print("variance ratio tests and margins OK")

if __name__=="__main__":
    main()
