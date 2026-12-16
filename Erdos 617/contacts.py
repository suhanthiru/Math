"""Rational certificate for contacts.md, the two-largest-deficits bound."""

from fractions import Fraction as F
from math import isqrt

R = F(1,500)
SCALE = 10**9
BANDS = ((160,20,0),(173,21,1),(187,22,2),(214,29,4),(300,37,7))


def below(x):
    return F(isqrt(x*SCALE**2//1),SCALE)


def above(x):
    return below(x)+F(1,SCALE)


def require(p,*data):
    if not p:
        raise ArithmeticError(*data)


def check(m):
    _,num,extra = next(row for row in BANDS if row[0]>m)
    t = F(num,20)
    D = F(m+1,1000),F(300-m,1000)
    V = D[0]/t+R,t*D[1]+R
    s = above(D[1]**2+R)+F(extra,50)
    S = (D[0]*D[1]+R)/s,s
    require(t>=1 and s*s>=D[1]**2+R and S[0]*s>=D[0]*D[1]+R)
    P = []
    for d,v in zip(D,V):
        h = 1-v-R
        p = 2/(h+below(h*h-2*d))
        require(p>=1 and p*(h-p*d/2)>=1)
        P.append(p)
    X = [p*d for p,d in zip(P,D)]
    modes = 0
    for i in (0,1):
        # The sources must be distinct from this target.
        src = (1,) if i==0 else (0,1)
        delta = S[i]
        A = max(D[l] for l in src)
        Vmax = max(V[l] for l in src)
        cap = F(0)
        for l in src:
            h = X[l]+V[l]-delta
            cap = max(cap,(h+above(h*h+4*delta*X[l]))/2)
        require(cap>0 and all(X[l]/cap+V[l]/(cap+delta)<=1 for l in src))
        intervals = [(F(m,1000),D[0])] if i==0 else [
           (j*D[1]/32,(j+1)*D[1]/32) for j in range(32)]
        for lo,hi in intervals:
            end = P[i]*hi
            Z = 1+lo-delta-2*R
            require(Z-2*end>cap,m,i,lo,'price')

            def price(x):
                b = max(cap,Z/2-x)
                return b*(Z-2*x-b)/2

            def row(x):
                return hi-x*(1-V[i]-x/2-R/2)

            require(row(end)<price(end),m,i,lo,'end')
            if row(0)<price(0):
                continue

            L1 = min(1-V[l]-R-X[l]/2 for l in src)
            L2 = min(L1,min(Z-2*V[l]-X[l] for l in src))
            require(min(L1,L2)>0,m,i,lo,'cut')
            base = (1-lo)*(hi*Vmax+(t+1)*R)/L1
            rate = (hi*A+R)/L2

            def cut(x):
                return base+rate*(1-x)
            h = 1-V[i]-R/2-rate
            disc = h*h-2*(hi-cut(0))
            require(disc>=0,m,i,lo,'root')
            split = min(end,max(F(0),h-below(disc)))
            require(row(split)<price(split),m,i,lo,'junction')
            for x in (F(0),split,min(split,max(F(0),Z/2-rate))):
                require(cut(x)<price(x),m,i,lo,'left')
            modes+=1
    return modes


def verify():
    cases=range(150,300)
    require(BANDS[0][1]==20 and BANDS[0][0]>150)
    count=sum(check(m) for m in cases)
    print('certified',len(cases)*33,'intervals,',count,'use a cut estimate')


if __name__=='__main__':
    verify()

