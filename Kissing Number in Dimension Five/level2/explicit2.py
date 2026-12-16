"""A second check of the explicit four-point certificate.

Use the exact (j,0) zonals of the published kernel to recover the
univariate polynomial. Isolate its sign using Sturm variation counts.
Collect the local values by binomial inversion of the aggregate score.
"""
from fractions import Fraction as F
from math import comb
from explicit import C,c,M,eta,b
from singletons import read_data,check
def ensure(ok):
    if not ok:raise ArithmeticError('independent verification failed')
def trim(p):
    while p and p[-1]==0:p.pop()
    return p
def remainder(g,h):
    r=g[:]
    while len(r)>=len(h):
        w=r[-1]/h[-1]
        for i in range(1,len(h)+1):r[-i]-=w*h[-i]
        trim(r)
    return [-x for x in r]
def sturm(p):
    q=[i*p[i] for i in range(1,len(p))]
    s=[p,q]
    while True:
        t=remainder(s[-2],s[-1])
        if not t:return s
        s.append(t)
def evalp(p,t):
    y=F(0)
    for v in reversed(p):y=t*y+v
    return y
def variations(chain,t):
    a=[evalp(p,t) for p in chain]
    ensure(a[0]<0)
    b=[x<0 for x in a if x]
    return sum(x!=y for x,y in zip(b,b[1:]))
def test():
    ensure(len(C)==11 and C[0]==1 and min(C)>=0 and 0<b and eta>0 and M==F(232,5))
    P=read_data(10);check(10)
    p=[F(0)]*11
    for i,m in enumerate(C):
        q=[F(0)]*(i+1)
        for (j,k,l,h),coef in P[i,0,0,0].items():
            ensure(k==l==h==0 and i>=j and (i-j)%2==0)
            q[j]+=coef
        scale=sum(q)
        ensure(scale>0)
        for j,z in enumerate(q):p[j]+=m*z/scale
    top=evalp(p,1)
    ensure(top==F(4638290757,100000000))
    p[0]+=b
    U=sturm(p)
    v,w=variations(U,F(-1)),variations(U,F(1,2))
    ensure(v==w)
    print('Sturm variations',v,w,'endpoint signs negative')
    # Aggregate the kernel over all subsets of a k-set, then invert.
    def aggregate(n):
        R=n+c-1
        return F((M*c)**2-2*M*c*n*R+R**2*n*top,M*c*c)
    for k in range(1,5):
        y=sum((-1)**(k-j)*comb(k,j)*aggregate(j) for j in range(k+1))
        h=F(0)
        if k>=2:
            t=sum((-1)**(k-j)*comb(k-2,j-2)*2*(j+c-1)**2 for j in range(2,k+1))
            ensure(t>0)
            y-=b*comb(k,2)*t/(M*c*c)
        if k==3:h=3*75*F(9,4)
        if k==4:h=6*75*F(9,2)
        lim=y+eta*h+int(k==1)
        ensure(lim<0)
        print('K',k,'slack',-lim)
    print('PASS closed interval and exact unions in the Tomar zonal basis')
if __name__=='__main__':test()
