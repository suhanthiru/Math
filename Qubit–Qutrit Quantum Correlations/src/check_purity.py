"""Rational proof of the qutrit purity exclusion. No external packages.
See manuscript/purity.tex. Run without the optimization flag.
"""
from fractions import Fraction as F
from itertools import permutations,product
from math import isqrt,comb
import argparse

def need(b,v=None):
    if not b:raise ArithmeticError(v)

def bern(p,a,b):
    # coefficients of (1+x)^n * p((a+b*x)/(1+x))
    z=[p[-1]]
    for i,c in enumerate(p[-2::-1],1):
        w=[comb(i,j)*c for j in range(i+1)]
        for j,t in enumerate(z):
            w[j]+=a*t
            w[j+1]+=b*t
        z=w
    return z

def curve():
    n=36
    p=[F(-1)]+[F(0)]*(n+2)
    for i in range(n+1):
        for j,v in enumerate([51,-72,31]):p[i+j]+=F(v,10*(2*i+3))
    k=16
    s=[c for j in range(k) for c in bern(p,F(j,k),F(j+1,k))]
    print('curve',len(s),'lower coefficient',float(min(s)),flush=True)
    need(min(s)>0)

def mat(d,m,b):
    p=[F(1,3)+d*x for x in m]
    u=[F(2,3)+d,F(1,3)-d,F(0)]
    c=F(93,100)+F(17,4)*d
    def L(i,j):
        q=p[i]*p[j]/2+(p[i]*u[j]+u[i]*p[j]+int(i==j)*u[i])/6
        return c*(1+int(i==j))-b[i]*b[j]*q
    return [[L(i,j) for j in range(3)] for i in range(3)]
def piv(M):
    # leading pivots by symmetric elimination
    for i in range(3):
        need(M[i][i]>0,M)
        for j in range(i+1,3):
            for k in range(i+1,3):
                M[j][k]-=M[i][k]*M[j][i]/M[i][i]
def triples():
    count=0
    for m in permutations([-1,0,1]):
        for b in product([F(1),F(5,2)],repeat=3):
            A,C,B=[mat(F(i,24),m,b) for i in range(3)]
            Y=[[4*C[j][k]-A[j][k]-B[j][k] for k in range(3)] for j in range(3)]
            for M in A,Y,B:
                piv(M)
                count+=1
    print(count,'positive definite coefficient matrices',flush=True)

def rootup(x):
    s=10**8
    return F(1+isqrt(s*s*x.numerator//x.denominator),s)

def balls(n):
    worst=F(0)
    scale=F(1,n)
    k=F(43,200);b=F(5,12)
    count=0
    top=F(0)
    for i in range((n+11)//12):
        d0=scale*i
        d=min(d0+scale,F(1,12))
        a=F(1,3)-d
        h2=F(1,96)-F(3,2)*d0*d0
        h=rootup(h2)
        C=(F(93,100)+F(17,4)*d)*F(31,10)
        cost=F(4,7)+F(37,5)*h2/a
        c0=rootup(1/(2*a))
        for j in range(n):
            t0=j*scale
            if t0*t0>h2:break
            t=min(t0+scale,h)
            e=rootup(h2-t0*t0)
            c=(e+3*rootup(F(2))*d*t)*c0
            l=F(1,3)-d/2-min(h/2,e*rootup(F(1,12))+t/2)-t*(t+rootup(F(2))*e)
            top=max(top,c*F(2,3)*rootup(1/a-1)/(1-rootup(k)))
            need(l>c*h*c0)
            ratio=c/l
            val=(k*(b/a+ratio*ratio*b/2)+ratio*ratio*cost*C)/(1-ratio*h*c0)**2
            if val>worst:
                worst=val
                loc=(i,j)
            count+=1
    print('mesh',n,'cells',count,'max delta',float(top),'max ratio',float(worst),'at',loc)
    need(top<F(4,15) and worst<1)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=1200)
    u=p.parse_args()
    curve()
    triples()
    balls(u.n)
