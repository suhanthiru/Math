"""Rational interval proof for the determinant bound on a tracial plane.
An integer u represents u/N. All primitive products and quotients have
nonnegative arguments. The upper variants round towards positive infinity.
"""
from collections import Counter
from functools import lru_cache
from math import isqrt,prod
N=2**64
def lo(*args):
    return prod(args)//(N**(len(args)-1))
def hi(*args):
    return -(-prod(args)//(N**(len(args)-1)))
def div(x,y):return x*N//y
def up(x,y):return -(-x*N//y)
def root(x):return isqrt(x*N)
def top(x):return isqrt(x*N)+1
@lru_cache(65536)
def field(s,n=12):
    # F(s)=1/T(s) from above.
    t=0
    for j in range(n,-1,-1):t=N//(2*j+1)+lo(s,t)
    return up(N,t)

def exponent(y0,y1,X1):
    # kappa at the point satisfying p(t)^2=y in [y0,y1].
    if not y0:return N
    f=field(max(0,N-y1))
    return up(2*N,3*N-min(N,up(hi(X1,f,f),y0)))

def cell(c,sign):
    # variables A, l/a, X. subscripts 0 and 1 give lower and upper bounds.
    a0,a1,r0,r1,x0,x1=c
    s0=N-hi(a1,a1);s1=N-lo(a0,a0)
    z0,z1=((N+r0)//2,(N+r1+1)//2) if sign>0 else ((N-r1)//2,(N-r0+1)//2)
    v0=N-z1
    Z0=lo(s0,z0,z0);Z1=hi(s1,z1,z1)
    X0=lo(x0,x0);X1=hi(x1,x1)
    U1=field(Z0)
    if 2*Z0>N or Z0>hi(X1,U1,U1):return 'orientation'
    C0=root(N-Z1);C1=top(N-Z0)
    # Lower/upper bounds on x^2.
    b0=lo(X0,C0,C0);b1=min(N-Z0,hi(X1,U1,U1))
    l2=lo(s0,r0,r0)
    f=field(l2)
    L0=root(N-hi(s1,r1,r1));L1=top(N-l2)
    B2=N-X1;B1=top(N-X0)
    n=root(max(0,lo(L0,L0)-hi(f,f,x1,x1)))
    U=N+hi(a1,B1);V=N+hi(L1,B1)
    H=div(N,top(U))
    if sign>0:m=H+div(r0,top(V))
    else:m=max(H-up(r1,root(N+n)),div(N-r1,top(V)))
    w=max(0,root(N+n)-top(U))
    w2=max(0,div(lo(x0,L0),top(V))-a1-top(V)+N)
    S=lo(m,m)+div(lo(r0,r0),V+hi(r0,r0,U))+max(
        div(lo(B2,B2,w,w),hi(N+X1,s1)),div(lo(w2,w2),s1))
    # k(z,x)(1-x^2)^2 is increasing in z^2 and decreasing in x^2.
    q=S//18-up(hi(z1,z1,N-b0,N-b0),10*N-4*(Z1+b0))
    if q<=0:return
    # Two integrated curvature bounds, including a short positive series.
    h=Z0+lo(s0,v0,v0)//6
    E=N//3+X0//5+h//30
    M=C1+(a1+L1+1)//2
    f0=lo(a0+L0,a0+L0)
    J=div(lo(E,N+(div(4*Z0,f0) if f0 else 0)),M)
    T=N//3+X0//5+lo(X0,X0)//7+lo(X0,X0,X0)//9
    J2=div(T,2*(N-h))
    p=max(J,J2)-up(hi(U1,U1),10*N-4*min(N,Z1+b1))
    if p<=0:return
    # Split the logarithmic derivative integral in half.
    K=exponent(N-s1,N-s0,X1)
    K2=exponent(lo(a0,L0),hi(a1,L1),X1)
    P=N-div(lo(max(0,2*N-K-K2)//2,a0),L1)
    den=lo(L0,L0+a0)
    alt=4*lo(s0,v0)
    if not den and not alt:return
    bds=[]
    if den:bds.append(up(z1,den))
    if alt:bds.append(up(N,alt))
    g=up(hi(f,P,min(bds)),3*N)
    g0=div(lo(C0,z0,N-b1),10*N-4*(Z0+b0))
    t=max(0,g-g0)
    if t*t<p*q:return 'Jensen' if J>=J2 else 'series'

def verify():
    counts=[]
    for sign in [1,-1]:
        leaves=Counter();depth=0
        stack=[((0,N,0,N,0,N),0)]
        while stack:
            c,k=stack.pop()
            reason=cell(c,sign)
            if reason:
                depth=max(depth,k)
                leaves[reason]+=1
            else:
                if k>=36:raise ArithmeticError(('not covered',sign,c,k))
                j=2*(k%3)
                m=(c[j]+c[j+1])//2
                stack.append((c[:j]+(m,)+c[j+1:],k+1))
                stack.append((c[:j+1]+(m,)+c[j+2:],k+1))
        print('sign',sign,'leaves',leaves.total(),dict(leaves),'depth',depth)
        counts.append(leaves.total())
    print('TRACIAL PLANE DETERMINANT VERIFIED',sum(counts))
    return counts
if __name__=='__main__':verify()
