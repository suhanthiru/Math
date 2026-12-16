"""Exact small sum of squares for triangular discrimination. Standard library.
Formal scalars x, X, y, Y, w0,w1,w2, r0,r1,r2 with X=conj(x), etc.
Coefficients are in Z[omega]; every full square is Hermitian.
"""
from itertools import product
import sys
I=(1,0)
def mul(c,d):
    a,b=c;u,v=d
    return a*u-b*v,a*v+b*u-b*v
class P(dict):
    def __add__(self,o):
        if isinstance(o,int):o=P({():(o,0)})
        res=P(self)
        for k,(c,d) in o.items():
            a,b=res.get(k,(0,0))
            if (a+c,b+d)!=(0,0):res[k]=(a+c,b+d)
            else:res.pop(k,None)
        return res
    __radd__=__add__
    def __mul__(self,o):
        if isinstance(o,int):o=P({():(o,0)})
        res=P()
        for a,x in self.items():
            for b,y in o.items():
                k=tuple(sorted(a+b))
                m,n=res.get(k,(0,0));u,v=mul(x,y)
                if (m+u,n+v)!=(0,0):res[k]=(m+u,n+v)
                else:res.pop(k,None)
        return res
    __rmul__=__mul__
    def __neg__(self):return self*(-1)
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return o+(-self)
    def star(self):
        return P({tuple(sorted(i^1 for i in k)):(a-b,-b) for k,(a,b) in self.items()})
    def sq(self):return self*self.star()
def verification(detail=False):
    x,X,y,Y,w0,w1,w2=[P({(i,):I}) for i in [0,1,2,3,4,6,8]]
    w=[w0,w1,w2]
    def om(i):return P({():[I,(0,1),(-1,-1)][i%3]})
    d=[x*om(i)+X*om(-i) for i in range(3)]
    h=[(x*om(i)-X*om(-i))*(om(1)-om(2)) for i in range(3)]
    if any(h[i]!=d[(i+1)%3]-d[i-1] for i in range(3)):raise ArithmeticError('difference')
    r=[u.star() for u in w]
    Dw=[a*b for a,b in zip(d,w)];Fw=[y*w[i-1]+Y*w[(i+1)%3] for i in range(3)]
    def dot(u,v):return sum(a.star()*b for a,b in zip(u,v))
    N=dot(w,w)
    m,n=dot(w,Dw),dot(w,Fw)
    A=sum(a.sq() for a in d)+6*y.sq()
    a=dot(Dw,Dw)+dot(Fw,Fw)
    c2=dot(Dw,Fw)+dot(Fw,Dw)
    T=16*(2*A*N*N+4*a*N-7*(m*m+n*n)+12*c2*N-6*m*n)
    def s(i,j):return sum(r[l]*w[(l-j)%3]*om(i*(l+j)) for l in range(3))
    def z(i,j):return x*s(i+1,j),X*s(i-1,j),y*s(i,j+1),Y*s(i,j-1)
    a,b,c,d0=z(0,0)
    zero=24*((a-b).sq()+(c-d0).sq())
    axis=0
    for i,j in [(1,0),(-1,0),(0,1),(0,-1)]:
        a,b,c,e=z(i,j)
        if j:a,b,c,e=c,e,a,b
        if i+j<0:a,b=b,a
        axis+=(2*(a-b)+3*(c+e)).sq()+29*(c-e).sq()
    diag=0
    for i,j in product([1,-1],repeat=2):
        a,b,c,e=z(i,j)
        if i<0:a,b=b,a
        if j<0:c,e=e,c
        u,v=a+c,b+e
        diag+=5*u.sq()+53*v.sq()+13*(u.star()*v+v.star()*u)+(a-b-c+e).sq()
    hol=0
    for i in range(3):
        A,B,C=w[i],w[(i+1)%3],w[i-1]
        H=h[i]*(A*A-4*B*C)+3*y*(B*B-2*C*A)-3*Y*(C*C-2*B*A)
        hol+=H.sq()
    # H = 3 times the linear combination used in the holomorphic lift.
    pieces=[zero,axis,diag,hol]
    D=3*T-3*(zero+axis+diag)-16*hol
    if '--table' in sys.argv:
        for q in [(0,0),(0,1),(2,2),(2,3),(0,2),(0,3)]:
            j=(q.count(3)-q.count(2))%3
            for u in [(4,4),(6,8)]:
                for v in [(5+2*j,5+2*j),(5+2*((j+1)%3),5+2*((j-1)%3))]:
                    key=tuple(sorted(q+u+v))
                    print(q,u,v,*[f.get(key,(0,0)) for f in [T,zero,axis,diag,hol]])
    if detail:
        keys=sorted(set().union(T,*pieces))
        for k in keys:print(k,*[g.get(k,(0,0)) for g in [T,*pieces]])
    if D:raise ArithmeticError((len(D),list(D.items())[:5]))
    if 5*53-13*13<=0:raise ArithmeticError('positive block')
    print(f'Exact Z[omega] identity passed. {len(T)} nonzero target monomials, determinant 96.')
if __name__=='__main__':verification('--detail' in sys.argv)
