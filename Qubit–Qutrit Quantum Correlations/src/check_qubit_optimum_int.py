"""Independent check, standard library only.

All intervals are pairs of signed integers measured in units of 2^-256.
Log reduces to [1,2] and uses the positive series for atanh. Curvature
is checked after a congruence with the Jacobian of (u+v,u*u+v*v).
The last test constructs the rational 8 x 8 state in integer units.
"""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json

N=256
U=1<<N

def need(flag,description):
    if not flag: raise ArithmeticError(description)

class I:
    def __init__(self,lo,hi):
        need(type(lo)==type(hi)==int and hi>=lo,'interval')
        self.lo,self.hi=lo,hi
    def __add__(self,y):
        y=iv(y)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,y):return self+(-iv(y))
    def __rsub__(self,y):return iv(y)+(-self)
    def __mul__(self,y):
        y=iv(y)
        a=[x*w for x in [self.lo,self.hi] for w in [y.lo,y.hi]]
        return I(min(a)//U,-(-max(a)//U))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=iv(y)
        need(y.lo>0,'positive divisor')
        terms=[(x*U,b) for x in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(h//k for h,k in terms),max(-(-h//k) for h,k in terms))
    def __rtruediv__(self,y):return iv(y)/self
    def __lt__(self,y):return self.hi<iv(y).lo
    def __gt__(self,y):return self.lo>iv(y).hi
    def __abs__(self):return I(0,max(abs(self.lo),abs(self.hi)))
    def __repr__(self):
        return '[%d,%d]/2^%d'%(self.lo,self.hi,N)

def iv(x):
    if isinstance(x,I):return x
    need(type(x)!=float,'binary float')
    x=Fraction(x)*U
    return I(x//1,-((-x)//1))

def sqrt(x):
    need(x.lo>=0,'sqrt')
    return I(isqrt(x.lo*U),1+isqrt(x.hi*U))

def reduced(a):
    # a in [1,2], so t in [0,1/3]. The omitted part of 2*atanh(t)
    # is at most 2*(1/3)^181/(1-1/9) < 2^-256.
    need(U<=a<=2*U,'reduction')
    t=iv(Fraction(a-U,a+U))
    t2=t*t
    r=I(0,0)
    for i in range(179,0,-2):
        r=r*t2+iv(Fraction(1,i))
    return 2*t*r+I(0,1)
L2=reduced(2*U)
def point_log(a):
    need(a>0,'log')
    k=a.bit_length()-N-1
    if k>=0:
        b=a>>k
        return I(reduced(b).lo,reduced(b+1).hi)+k*L2
    return reduced(a<<(-k))+k*L2

def log(x):
    return I(point_log(x.lo).lo,point_log(x.hi).hi)
def at(x):return log((1+x)/(1-x))/2
def f(x):return x*at(x)+log(1-x*x)/2
def B(l):return f(sqrt(l*l/2))-2*f(l/2)

def cases(l,s):
    delta=sqrt(2*s-l*l)
    u,v=(l+delta)/2,(l-delta)/2
    A=at(delta/(1-u*v))/delta
    t=at(sqrt(s))/sqrt(s)
    # 2*T'(s) minus the penalty 2 obtained from (ds)^2/2.
    q=(1/(1-s)-t)/s-2
    w=(1/(1-l*l/2)-1/(1-l*l/4)+1)/2
    c=A-1/(1-u*u)+q*u*u-w
    d=A-1/(1-v*v)+q*v*v-w
    e=q*u*v-w
    cross=v*(1/(1-u*u)-A)+u*(1/(1-v*v)-A)
    return c,c*d-e*e,t-A,cross

def cell(k,p,d,n):
    return I(iv(Fraction(k*n+d,n*p)).lo,iv(Fraction(k*n+d+1,n*p)).hi)

def curvature():
    for i in range(8):
        l=cell(103725,100000,2*i,8)
        l=I(l.lo,cell(103725,100000,2*i+1,8).hi)
        for j in range(6):
            s=cell(99064,100000,j,1)
            c,det,_,cross=cases(l,s)
            need(c>0 and det>0 and cross>0,('curvature',i,j,c,det))
    need(cases(iv('1.03727'),iv('0.99064'))[2]<0 and
         cases(iv('1.03725'),iv('0.99070'))[2]>0,'bracket via positive mixed derivative')
    print('8 x 6 boxes verified by congruence')

def check():
    data=json.loads(Path('inputs/qubit-optimum.json').read_text(encoding='utf-8'))
    bound=iv('0.01619354057')
    need(B(iv(1))<bound,'small sum')
    w=sqrt(iv(8)/9)
    need(at(w)/w>iv(9)/5,'large sum')
    pos=3000000000
    covered=False
    for a,b,c,d in sorted(data['supports']):
        need(all(type(x)==int for x in (a,b,c,d)),'integer data')
        if a==3111810000 and pos==3111750000:
            covered=True
            pos=a
        need(pos==a<b,'tiling')
        pos=b
        u,v=iv(c)/10**14,iv(d)/10**14
        l=u+v
        s=u*u+v*v
        need(0<v<u and s<1,'support')
        K=f(sqrt(s))-f(u)-f(v)
        A=at((u-v)/(1-u*v))/(u-v)
        p=u*A-at(u)
        q=(at(sqrt(s))/sqrt(s)-A)/2
        for L in [iv(a)/3000000000,iv(b)/3000000000]:
            # At both endpoints the true s' lies between L^2/2 and 1.
            # Use affine extrapolation of L^2/2 at l, valid on the whole segment.
            g=B(L)-bound-(K+p*(L-l))
            need(g<q*(1-s) and g<q*((L-l)*l+l*l/2-s),'line')
    need(covered and pos==4*10**9,'endpoints')
    print('all support comparisons and interval endpoints verified')
    curvature()
    u,v=iv(data['u']),iv(data['v'])
    l=u+v
    s=u*u+v*v
    need(iv('1.03725')<l<iv('1.03727') and iv('.99064')<s<iv('.99070'),'point')
    A=at((u-v)/(1-u*v))/(u-v)
    r=sqrt(s)
    w=B(l)-f(r)+f(u)+f(v)
    grad1=at(l/sqrt(iv(2)))/sqrt(iv(2))-at(l/2)-u*A+at(u)
    grad2=(A-at(r)/r)/2
    need(abs(grad1)+abs(grad2)<iv('1e-47'),'small gradient')
    lower=iv('0.01619354058275552281298703035652975318427147929547')
    need(lower<w and w+(abs(grad1)+abs(grad2))*(abs(grad1)+abs(grad2))<lower+iv('1e-50'),'maximum')
    print('maximum bracket width 10^-50 verified')
    explicit(data,lower)

def explicit(data,lower):
    D=10**50
    u=Fraction(data['u'])*D
    v=Fraction(data['v'])*D
    need(u.denominator==v.denominator==1,'denominator')
    u,v=int(u),int(v)
    s=u*u+v*v
    need(s<D*D,'positive definite qubit blocks')
    a=[1,0,1,0]
    b=[0,1,0,-1]
    P=[[D+v,u],[u,D-v]] # order Z+,Z-
    T=[[D+u,v],[v,D-u]]
    M=[[P[i//4][j//4]*a[i%4]*a[j%4]+T[i//4][j//4]*b[i%4]*b[j%4]
         for j in range(8)] for i in range(8)]
    need(sum(M[i][i] for i in range(8))==8*D,'trace')
    def mul(A,B):
        return [[sum(A[i][k]*B[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
    M2=mul(M,M)
    M3=mul(M,M2)
    # X[(X-2D)^2-4s] vanishes. Trace and trace of the square fix multiplicities.
    need(all(M3[i][j]-4*D*M2[i][j]+4*(D*D-s)*M[i][j]==0
             for i in range(8) for j in range(8)),'spectrum')
    need(sum(M2[i][i] for i in range(8))==16*(D*D+s),'trace square')
    A=[[sum(M[i*4+k][j*4+k] for k in range(4)) for j in range(2)] for i in range(2)]
    B=[[M[i][j]+M[i+4][j+4] for j in range(4)] for i in range(4)]
    need([[sum(B[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
         ==[[4*D*t for t in row] for row in B],'Bob spectrum')
    det=A[0][0]*A[1][1]-A[0][1]*A[1][0]
    S=lambda a:-sum(t*log(t) for t in a)
    def pair(d):
        return [(1+d)/2,(1-d)/2]
    chi=S(pair(sqrt(1-iv(det)/(16*D*D))))+L2-S(
        [t/2 for t in pair(sqrt(iv(s))/D)]*2)
    def info(tab,n):
        p=[[iv(t)/n for t in row] for row in tab]
        return S([sum(row) for row in p])+S([sum(c) for c in zip(*p)])-S(p[0]+p[1])
    Q=info([[M[i*4+j][i*4+j] for j in range(4)] for i in range(2)],8*D)
    R=info([[sum((-1)**(i*(p//4+q//4))*[1,0,-1,0][(j*(p-q))%4]*M[p][q]
                 for p in range(8) for q in range(8))
                 for j in range(4)] for i in range(2)],64*D)
    need(lower<Q+R-chi<lower+iv('1e-50'),'direct 2 x 4 witness')
    print('physical state and both joint tables independently verified')
if __name__=='__main__':check()
