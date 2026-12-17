"""Exact positivity on the three compact intervals for the anchor constant.

Polynomials use increasing powers. The Möbius substitution
a=(l+h*u)/(1+u) maps u>=0 to [l,h). Check the endpoint separately.
"""
import argparse,math
from fractions import Fraction as F

class P(list):
    def __init__(self,v):
        super().__init__(v if isinstance(v,(list,tuple)) else [v])
        while len(self)>1 and not self[-1]:self.pop()
    def __add__(self,r):
        t=P(r)
        v=[0]*max(len(self),len(t))
        for i,x in enumerate(self):v[i]+=x
        for i,x in enumerate(t):v[i]+=x
        return P(v)
    __radd__=__add__
    def __neg__(self):return P([-v for v in self])
    def __sub__(self,r):return self+-P(r)
    def __rsub__(self,r):return -self+r
    def __mul__(self,r):
        w=P(r)
        v=[0]*(len(w)+len(self)-1)
        for i,x in enumerate(self):
            for j,y in enumerate(w):v[i+j]+=x*y
        return P(v)
    __rmul__=__mul__
    def __pow__(self,k):
        if k==0:return P(1)
        h=self**(k//2)
        return h*h*self if k%2 else h*h
    def __truediv__(self,z):return self*F(1,z)

def vals(part):
    a=P([0,1])
    s=1-a*a
    r=(5-a)*(6-(1+a)*a**4)/36
    if part==0:
        g=(1+a)/2+a*F(26,45)
        return [r-g*g,(5-a)*s/6-g*(1+a)/2]
    eta=1-(1+a)*(1+a*a)*s/24
    m=a*a*(1+a)
    L,J=(P(1),P(1))if part==1 else (1+9*a-6*a*a,6*(1-a))
    B=4*L*L-L*J-2*J*J
    Q=3*L*J
    checks=[L,L-J,36*L**2*r-((3+a)*L+4*a*J)**2]
    if part<=2:
        h=4*Q**2
        p=m*h-a*s*B**2
        q=m*h+a*s*(2*Q-B)**2
    else:
        checks.append(3*B-4*Q)
        h=3*L
        p=m*h-a*(1+a)*(B-Q)/6
        q=m*h
    return checks+[p,q,2*eta*((p+q)**2+4*p*q)-(1+a)**2*h*(p+q)]

def convert(p,l,h):
    t=P([l,h]);r=P([1,1])
    n=len(p)-1
    b=sum((t**k)*x*r**(n-k)for k,x in enumerate(p))
    c=list(b)+[0]*(n+1-len(b))
    d=math.lcm(*(F(v).denominator for v in c))
    return [int(d*v)for v in c],d

def proof(verbose=False):
    count=zero=0
    edges=[0,F(7,20),F(2,5),F(3,5),1]
    for i,(l,h)in enumerate(zip(edges,edges[1:])):
        rows=[]
        for j,p in enumerate(vals(i)):
            b,d=convert(p,l,h)
            if verbose:print(i,j,':',b,'/',d)
            if min(b)<0:raise ValueError((i,j,l,h,b))
            if i==1 and j==1:assert b==[0]
            elif i==3 and j==2:assert min(b[:-1])>=0 and b[0]>0 and b[-1]==0
            elif min(b)<=0:raise ValueError(('strict',i,j,b))
            count+=len(b);zero+=b.count(0)
            rows.append((len(b)-1,b.count(0)))
        print('a in',str(l),str(h),'(degree, zeros)',rows)
    print('nonnegative coefficients',count,'zero',zero)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--table',action='store_true')
    proof(p.parse_args().table)
