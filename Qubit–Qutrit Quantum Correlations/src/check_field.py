"""Hyperbolic-series certificate for a qubit conditional entropy curvature.
Standard-library Laurent polynomials in v, k, and exp(k)."""
from collections import defaultdict
from math import prod,factorial
from fractions import Fraction as F
import argparse
class P:
    def __init__(self,p):
        self.d=p if isinstance(p,dict) else {(0,0,0):F(p)}
    def __add__(self,p):
        d=self.d.copy()
        for key,r in (p if isinstance(p,P) else P(p)).d.items():d[key]=d.get(key,0)+r
        return P({k:v for k,v in d.items() if v})
    __radd__=__add__
    def __neg__(self):return P({k:-v for k,v in self.d.items()})
    def __sub__(self,p):return self+(-p)
    def __rsub__(self,p):return -self+p
    def __mul__(self,p):
        d=defaultdict(F)
        for (i,j,u),r in self.d.items():
            for (q,t,l),s in (p if isinstance(p,P) else P(p)).d.items():
                d[i+q,j+t,u+l]+=r*s
        return P({k:v for k,v in d.items() if v})
    __rmul__=__mul__
    def __pow__(self,n):
        z=P(1)
        for i in range(n):z=z*self
        return z
def gam(A=F(1,30),B=F(1,5)):
    v=P({(1,0,0):F(1)});k=P({(0,1,0):F(1)})
    C=P({(0,0,1):F(1,2),(0,0,-1):F(1,2)})
    S=P({(0,0,1):F(1,2),(0,0,-1):F(-1,2)})
    return (1+v)*(k*C-S)**2*C**4*(1+v*(1+F(2,3)*k**2))**2*(1+v*C**2)**3-\
        k**4*(k+v*S*C)**2*(((1+v)*C**2*F(1,3)+S**2*A)*(1+v*C**2)+v*(1+v)*S**2*C**2*B)**2

def taylor(row,n):
    return sum(r*prod(range(n-j+1,n+1))*w**(n-j) for (j,w),r in row.items() if j<=n)

def scan():
    for a,b in [(F(1,32),F(19,100)),(F(1,30),F(1,5)),(F(0),F(1,5)),(F(1,36),F(1,6))]:
        W=gam(a,b)
        print('coeffs',a,b)
        for i in range(7):
            row={(j,w):r for (u,j,w),r in W.d.items() if u==i}
            L=[(n,taylor(row,n)) for n in range(0,180,2)]
            print(i,len(row),'first',next((n,r) for n,r in L if r),'bad',[(n,float(y/factorial(n))) for n,y in L if y<0][:12])
def verify():
    W=gam()
    N=256
    def check(ok):
        if not ok:raise ArithmeticError('series certificate failed')
    check(all(0<=i<=6 and j<=8 and abs(w)<=12 for i,j,w in W.d))
    for i in range(7):
        row={(j,w):r for (u,j,w),r in W.d.items() if u==i}
        check(all(row.get((j,-w))==(-1)**j*r for (j,w),r in row.items()))
        check(all(taylor(row,n)==0 for n in range(10)))
        check(all(taylor(row,n)>0 for n in range(10,N,2)))
        # For even n >= N the missing half contributes by reflection.
        H,m=max((w,j) for j,w in row)
        lead=row[m,H]*prod(range(N-m+1,N+1))*H**(N-m)
        neg=0
        for (j,w),r in row.items():
            if w<=0 or r>0:continue
            check(w*(N+1-m)<=H*(N+1-j))
            neg-=r*prod(range(N-j+1,N+1))*w**(N-j)
        check(lead>neg)
        print(i,'exponent/degree',H,m,'first',taylor(row,10),
              '1000 x negative ratio upper',1+int(1000*neg/lead))
    print('FIELD CURVATURE VERIFIED')
if __name__=='__main__':verify()
