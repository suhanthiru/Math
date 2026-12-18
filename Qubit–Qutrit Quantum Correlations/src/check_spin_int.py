"""Independent outward bounds using only integers. Fixed-point log
via an atanh series after binary range reduction, plus Machin's formula.
No matrix eigensolver and no interval library are used.
"""
from math import isqrt
S=10**70
def divup(x,y):return -((-x)//y)
class I:
    def __init__(self,a,b=None):
        self.a,self.b=(a*S,a*S)if b is None else (a,b)
        if self.a>self.b:raise ArithmeticError()
    def __add__(x,y):
        if type(y)is int:y=I(y)
        return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):return I(-x.b,-x.a)
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        if type(y)is int:y=I(y)
        t=[x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b]
        return I(min(t)//S,divup(max(t),S))
    __rmul__=__mul__
    def __truediv__(x,y):
        if type(y)is int:y=I(y)
        if not y.a>0:raise ValueError('division')
        return x*I(S*S//y.b,divup(S*S,y.a))
    def root(x):
        return I(isqrt(x.a*S),isqrt(x.b*S)+1)
    def test(x,a,b,k):
        if not a*S<x.a*10**k<=x.b*10**k<b*S:
            raise ArithmeticError((a,b,x.a,x.b,k))
def series(t,sign=1):
    if 3*max(abs(t.a),abs(t.b))>S+100:raise ValueError('series range')
    z=t
    w=I(0)
    # t^201/(201*(1-t^2)) < 10^-90 for |t| <= 0.334
    for i in range(100):
        w=w+z/(2*i+1)
        z=sign*z*t*t
    return w+I(-1,1)
def log(t):
    k=0
    while t.b>2*S:
        t=t/2
        k+=1
    while t.a<S:
        t=2*t
        k-=1
    return 2*(k*series(I(1)/3)+series((t-1)/(t+1)))
pi=16*series(I(1)/5,-1)-4*series(I(1)/239,-1)
def h(u):
    p=(1-u)/2
    return -(p*log(p)+(1-p)*log(1-p))
def g(u):return u*log((1+u)/(1-u))/2
def point(k):
    z=1-I(k)/4000
    x=I(k)/40000
    r=(z*z+x*x).root()
    # Local Q-basis Jensen gaps in negentropy after removing the Z part,
    # spin entropy production and the comparison replacing its Z loss.
    return h(z)-h(r),g(r)-g(z),z*z*(g(r)/(r*r))-g(z)+pi*x*x/(2*(1+(1-r*r).root()))
if __name__=='__main__':
    vals=[(a+c)/2-b for a,b,c in zip(*map(point,[1,2,3]))]
    for val,(a,b)in zip(vals,[(1066633,1066634),(1145208,1145209),(-61381,-61380)]):
        val.test(a,b,15)
        print(a,b,'times 10^-15')
    print('rational spin obstruction checks passed')
