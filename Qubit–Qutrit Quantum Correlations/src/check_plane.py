"""Integer-only verifier of the two Gibbs-plane covers.

No external dependencies.  All interval endpoints are integer multiples of 2^-112.
Bernstein coefficients are not used. A nonempty leaf is accepted only on a
positive lower bound. The cover is a binary tree with deterministic splits.
Use --make to generate the certificate under a specified path.
"""
import argparse,base64,hashlib,json,math,zlib
from functools import lru_cache
from pathlib import Path

BITS=112
N=1<<BITS
DEFAULT=Path('inputs/plane_covers.json')

def check(ok,msg):
    if not ok:raise ValueError(msg)

class I:
    __slots__=('a','b')
    def __init__(self,a,b=None):
        self.a=a
        self.b=a if b is None else b
    def __neg__(self):return I(-self.b,-self.a)
    def __add__(self,x):
        if isinstance(x,int):return I(self.a+x*N,self.b+x*N)
        return I(self.a+x.a,self.b+x.b)
    __radd__=__add__
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return -self+x
    def __mul__(self,x):
        a,b=self.a,self.b
        if isinstance(x,int):
            return I(a*x,b*x) if x>=0 else I(b*x,a*x)
        c,d=x.a,x.b
        if a>=0 and c>=0:return I(a*c//N,-((-b*d)//N))
        v=a*c,a*d,b*c,b*d
        return I(min(v)//N,-((-max(v))//N))
    __rmul__=__mul__
    def __truediv__(self,x):
        if isinstance(x,int):
            check(x>0,'nonpositive divisor')
            return I(self.a//x,-((-self.b)//x))
        check(x.a>0,'denominator')
        return self*I((N*N)//x.b,-((-N*N)//x.a))
    def square(self):
        a,b=self.a,self.b
        return I((max(0,a,-b)**2)//N,-((-max(a*a,b*b))//N))
    def sqrt(self):
        check(self.a>=0,'sqrt domain')
        return I(math.isqrt(N*self.a),math.isqrt(N*self.b)+1)
    def pos(self):return I(max(0,self.a),max(0,self.b))

def span(a,b):
    check(a.a<=b.b,'endpoint order')
    return I(a.a,b.b)
one=I(N);zero=I(0)
@lru_cache(None)
def ex(x):
    """exp(x/2^112), 0<=x/2^112<=64, degree 32 on [0,1/2]."""
    check(0<=x<=64*N,'exp domain')
    y=I(x)/128
    f=one
    for i in range(32,0,-1):f=one+f*y/i
    # Remainder <= 2*(1/2)^33/33! < 2^-112.
    f=I(f.a,f.b+1)
    for _ in range(7):f=f.square()
    return f
def exp(x):return span(ex(x.a),ex(x.b))
def sinhc(x):
    if x.b==0:return one
    if x.a==0:return span(one,sinhc(I(x.b)))
    z=exp(x)
    return (z-one/z)/(x*2)
def cosh(x):
    z=exp(x)
    return (z+one/z)/2
def sigma(x):
    # Strictly decreasing. This is also its continuous value at zero.
    return 2*one/(exp(x)*sinhc(x))

class Proof:
    def __init__(self,k):
        check(k in (1,2),'wrong plane')
        self.k=k
        self.M=one*k/6
        self.L=one*(3-k)/6
        self.d=self.M.sqrt()
        self.l=self.L.sqrt()
        self.cp=one/2+2*self.M-2*self.d
        self.cm=one/2+2*self.M+2*self.d
        self.smallest=None
    def small(self,n=1024):
        """All U<=1. Coefficients of the increments in cosh L_i."""
        d,l,L=self.d,self.l,self.L
        a=zero;low=one.a
        for j in range(1,n+1):
            b=one*j/n
            u=span(a,b)
            C=span(cosh(a*l),cosh(b*l));H=span(sinhc(a*l),sinhc(b*l))
            p=exp(2*d*u);t=span(sigma(b),sigma(a))
            def f(e,h,y,r):
                return L*(p if e>0 else one/p)*((1-(1-e*d)*u*r)*(y-(1-e*d)*u*h)
                                     -t*((h+y*r)/2+e*d*u*h*r))
            def g(c,h,y,r):
                return 2*((1-d)*c-L*u*h)*((1+d)*y-L*u*r)-t*L*(h*y+c*r)
            here=[]
            for sign in (1,-1):
                arg=1-(1-sign*d)*u/3
                check(arg.a>0,'quadratic coefficient bound')
                here.append(arg.square()-t*(one/3+max(0,sign)*d*u/9))
            for r in [zero,one/3]:
                here.append(2*f(1,H,C,r)+g(1,r,C,H)-C/3)
                here.append(2*f(-1,H,C,r)+g(C,H,1,r)-C/3)
                for s in [zero,one/3]:here.append(g(1,r,1,s)-one/3)
            low=min(low,min(z.a for z in here))
            check(low>0,('small interval',j,[z.a for z in here]))
            a=b
        check(a.a==a.b==N,'small partition')
        print('d^2 =',self.k,'/ 6. Small intervals:',n,'coefficient test lower bound times 10^6:',low*10**6//N,flush=True)
    @lru_cache(None)
    def terms(self,x):
        u=I(x)
        return exp(2*self.d*u),sigma(u),sinhc(2*self.d*u)
    @lru_cache(None)
    def x(self,X):
        t=I(X)
        c=cosh(t);r=sinhc(t)/c
        return c,r,(r*t).square()
    def face(self,z):
        a,b,u,v,w,y=z
        lmin=(self.l*I(a)).a
        if v<lmin or y<lmin:return True
        d,L=self.d,self.L
        c,r,_=self.x(max(u,lmin));C,R,k=self.x(v)
        e,s,_=self.x(max(w,lmin));E,S,j=self.x(y)
        p,t,_=self.terms(a);P,_,H=self.terms(b)
        a,b=I(a),I(b)
        g=self.cp*p+self.cm/P-4*self.M*t*H
        # At the upper ends of L_+,L_- and the lower end of U.
        h1=(k-L*a.square()*R.square()).pos().sqrt()
        h2=(j-L*a.square()*S.square()).pos().sqrt()
        A=(1-d-L*b*r).pos()
        D=(1+d-L*b*s).pos()
        def distance2(m,S,s):
            return (1-m*b*s).pos().square()+(m*a*S-1).pos().square()
        k1=L*(distance2(1-d,R,r)-t*(r+d*b*r.square()))
        k2=L*(distance2(1+d,S,s)-t*(s-d*a*S.square()).pos())
        k3=(2*A*D-h1*h2/3).pos()-t*L*(r+s)
        g+=k1*span(c.square()*p,C.square()*P)
        g+=k2*span(e.square()/P,E.square()/p)
        g+=k3*span(c*e,C*E)
        if g.a>0:
            if self.smallest is None or g.a<self.smallest:self.smallest=g.a
            return True
        return False
    def middle(self,data=None):
        """Some leaves are outside the physical domain and are discarded."""
        buf=bytearray(); n=0;mx=0;stack=[((N,12*N,0,48*N,0,48*N),0)]
        while stack:
            z,h=stack.pop()
            if data is None:bit=0 if self.face(z) else 1
            else:
                check(len(buf)<len(data),'truncated tree')
                bit=data[len(buf)]
                check(bit in (0,1),'invalid bit')
                if bit==0:check(self.face(z),('failed leaf',n,z))
            buf.append(bit)
            if bit==0:
                n+=1
                mx=max(h,mx)
                continue
            widths=[(z[j+1]-z[j])*(3 if j==0 else 1) for j in (0,2,4)]
            i=2*widths.index(max(widths))
            v=z[i]+z[i+1]
            check(h<90 and v%2==0 and z[i]<z[i+1],'split')
            m=v//2
            stack.append((z[:i]+(m,)+z[i+1:],h+1))
            stack.append((z[:i+1]+(m,)+z[i+2:],h+1))
        check(data is None or buf==data,'extraneous nodes')
        print('Middle box leaves:',n,'max depth:',mx,'minimum positive lower bound times 10^12:',self.smallest*10**12//N,flush=True)
        return buf

def main():
    p=argparse.ArgumentParser()
    p.add_argument('path',type=Path,nargs='?',default=DEFAULT)
    p.add_argument('--make',action='store_true')
    a=p.parse_args()
    if a.make:trees={}
    else:trees=json.loads(a.path.read_bytes())
    for k in (1,2):
        o=Proof(k)
        o.small()
        if a.make:trees[str(k)]=base64.b64encode(zlib.compress(o.middle(),9)).decode('ascii')
        else:o.middle(zlib.decompress(base64.b64decode(trees[str(k)],validate=True)))
    if a.make:a.path.write_bytes((json.dumps(trees,sort_keys=True)+'\n').encode())
    print('SHA256',hashlib.sha256(a.path.read_bytes()).hexdigest())
    print('VERIFIED')
if __name__=='__main__':main()
