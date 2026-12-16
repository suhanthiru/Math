"""Check the two-pivot deficit bound in pair.md by exact rational arithmetic."""
from fractions import Fraction as Q
from math import isqrt

R = Q(1, 1000)
LIMIT = Q(235, 1000)
SCALE = 10**9


def sqrt_floor(t):
    if t < 0:
        raise ValueError("negative radicand", float(t))
    return Q(isqrt(t.numerator*SCALE**2//t.denominator), SCALE)


def require(ok, *data):
    if not ok:
        raise ValueError("failed inequality", *map(float,data))


def certify(lower, D, a):
    d = (D, a)
    v = max(a,Q(55,1000))
    V = (R+D*a/v, R+v)
    s = min(Q(225,1000), Q(49,100)-3*a)
    S = ((D*a+R)/s, s)
    require((V[0]-R)*(V[1]-R)>=D*a and V[1]-R>=a, D, a)
    require(S[0]*S[1]>=D*a+R and S[1]*S[1]>=a*a+R,D,a)
    P = []
    for b,m in zip(d,V):
        t = 1-m-R
        p = 2/(t+sqrt_floor(t*t-2*b))
        require(1<=p<=2 and p*(t-p*b/2)>=1,D,a,p)
        P.append(p)
    X = [p*b for p,b in zip(P,d)]
    start = max(Q(0), lower-(P[1]-1)*(1-lower))
    cut = [(1-b-z)/2 for b,z in zip(d,S)]
    pay = []
    for i in range(2):
        b,m,L = d[i],V[i],cut[i]
        lo = start if i==0 else Q(0)
        t = L+b-lo-R
        H = b-lo*(1-m-lo/2-R/2)
        q = min(L+b-X[i]-R, (t+sqrt_floor(t*t-2*H))/2)
        require(0<q<=L and L<Q(1,2) and L-q>=(P[i]-1)*b+R,D,a,q)
        for x in (lo,X[i]):
            require(2*q*(L-q+b-x-R)>=b-x*(1-m-x/2-R/2),D,a,x,q)
        pay.append(q)
    for i in range(2):
        target = pay[1] if not i else min(pay)
        require(target>X[i]+R, D,a,target)
        if target >= X[i]+V[i]:
            continue
        for j in ([1] if not i else [0,1]):
            for u in (target,X[i]+V[i]):
                gap = 1-d[j]-cut[j]-max(0,u-pay[j])-R
                require((u-X[i]-R)*gap > d[i]*d[j], D,a,u,gap)


def verify():
    certify(Q(0),LIMIT/2,LIMIT/2)
    steps = 1175
    for j in range(steps):
        low = LIMIT/2 + Q(j,10000)
        certify(low,low+Q(1,10000),LIMIT-low)
    print("certified", steps+1, "intervals with r >= 1000")


if __name__ == "__main__":
    verify()
