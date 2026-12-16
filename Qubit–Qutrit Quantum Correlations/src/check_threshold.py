"""Exact lower bound for the equal-prior gap from 16 thresholds.

The default proof uses only the standard library. --arb performs a second
evaluation, with summation by parts and a different formula for the entropy.
"""
from fractions import Fraction as Q
from math import isqrt
import argparse
N=1<<128
class Interval:
    def __init__(self,l,r=None):
        self.l=Q(l);self.r=Q(r) if r is not None else Q(l)
        if self.l>self.r:raise ArithmeticError('reversed enclosure')
    def __add__(self,o):
        y=box(o);return Interval(self.l+y.l,self.r+y.r)
    __radd__=__add__
    def __neg__(self):return Interval(-self.r,-self.l)
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return -self+o
    def __mul__(self,o):
        y=box(o);v=[u*z for u in (self.l,self.r) for z in (y.l,y.r)]
        return Interval(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,o):
        y=box(o)
        if y.l<=0<=y.r:raise ZeroDivisionError
        return self*Interval(1/y.r,1/y.l)
    def __rtruediv__(self,o):return box(o)/self
    def outward(self):
        return Interval(Q((N*self.l)//1,N),Q(-((-N*self.r)//1),N))
def box(x):return x if isinstance(x,Interval) else Interval(x)
def root(x):
    if not isinstance(x,Q) or x<=0:raise ValueError('rational radicand')
    a=isqrt((x*N*N)//1)
    return Interval(Q(a,N),Q(a+1,N))

def log_unit(x):
    if not 1<=x<=2:raise ValueError('range')
    t=(x-1)/(x+1)
    s=sum(2*t**k/k for k in range(1,96,2))
    return Interval(s,s+2*Q(1,3)**97/97/Q(8,9)).outward()
log_two=log_unit(Q(2))
def log_point(q):
    if not 0<q<=1:raise ValueError('log argument')
    k=0
    while q<1:q*=2;k+=1
    return log_unit(q)-k*log_two
def log(u):
    return Interval(log_point(box(u).l).l,log_point(box(u).r).r)
def h(u):
    def term(x):
        if x.l==x.r==0:return Interval(0)
        return -x*log(x)
    x=(box(u)+1)/2
    return term(x)+term(1-x)

def exact(verbose=False):
    a=Q(-3,4);b=Q(8,25)
    t=[b+i*(1-b)/16 for i in range(17)]
    def f(x):return -h((1+x)/2)
    v=(1+a)/2
    # -h((1+x)/2)' = atanh((1+x)/2)/2
    d=(log((1+v)/2)-log((1-v)/2))/4
    C=(f(b)-f(a)-d*(b-a))/((b-a)**2)
    if C.l<=0:raise ArithmeticError('curvature')
    P=lambda x:f(a)+d*(x-a)+C*(x-a)**2
    val=h(root(Q(1,2)))+2*f(Q(0))-2*P(Q(0))-4*C/3
    s=Interval(0)
    for j in range(16):
        x,y=t[j:j+2]
        r=(f(y)-P(y)-f(x)+P(x))/(y-x)
        K=(1+root((1+2*x*x)/3))/2-x
        if K.l<root(Q(2,3)).r-x or r.l<=s.r:raise ArithmeticError('sign')
        if verbose:print(j,x,float(K.l),float((r-s).l))
        val=val-(r-s)*K
        s=r
    if not Q(12152295,10**8)<val.l<=val.r<Q(12152297,10**8):
        raise ArithmeticError('gap')
    return val

def independent():
    from flint import arb,ctx
    old=ctx.prec
    try:
        for prec in (192,256):
            ctx.prec=prec
            def f(x):
                if x==1:return arb(0)
                t=(1+x)/2
                return t*t.atanh()+(1-t*t).log()/2-arb(2).log()
            v=arb(1)/arb(2).sqrt()
            a=-arb(3)/4
            T=[arb(32)/100+arb(17)*i/400 for i in range(17)]
            T[-1]=arb(1)
            d=(arb(1)/8).atanh()/2
            h2=(f(T[0])-f(a)-d*(T[0]-a))/(T[0]-a)**2
            Q0=f(a)-a*d+h2*a*a
            def r(x):return f(x)-Q0-(d-2*a*h2)*x-h2*x*x
            def H(x):return (1+((1+2*x*x)/3).sqrt())/2-x
            val=-f(2*v-1)+2*f(arb(0))-2*Q0-4*h2/3
            for i,j in zip(T,T[1:]):
                val-=(r(j)-r(i))*(H(i)-H(j))/(j-i)
            if not (val>arb('0.12152295') and val<arb('0.12152297')):
                raise ArithmeticError('Arb')
            print('Arb',prec,val)
    finally:ctx.prec=old

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--arb',action='store_true')
    p.add_argument('--table',action='store_true')
    args=p.parse_args()
    z=exact(args.table)
    d=10**26
    print('Rational interval x 10^26',z.l*d//1,-((-z.r*d)//1))
    if args.arb:independent()
