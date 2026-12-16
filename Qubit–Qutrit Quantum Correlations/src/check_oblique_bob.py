"""Integer interval verification of the qubit Bob bounds in the oblique proof."""
from math import isqrt
from collections import Counter

N = 1 << 46

def lo(a,b):
    return (a*b)//N

def hi(a,b):
    return -lo(-a,b)

def square(a,A):
    return (0 if a<=0<=A else min(a*a,A*A)//N,-(-max(a*a,A*A)//N))

def product(a,A,b,B):
    v=a*b,a*B,A*b,A*B
    return min(v)//N,-(-max(v)//N)

def test(d,D,r,R,far):
    # d >= 0. r may have either sign.
    y,Y=square(d,D)
    x,X=square(r,R)
    a,A=isqrt(N*(N-Y)//8),isqrt(N*(N-y)//8)+1
    m,M=N-X,N-x
    z,Z=product(d,D,r,R)
    l,L=a-Z,A-z
    q,Q=square(l,L)
    n,P=lo(m,m+q),hi(M,M+Q)
    u,U=product(a,A,r,R)
    wedge=square(u-D,U-d)[0]
    if far:
        return 200*wedge>43*(3*Q+hi(Y,P))
    # C >= sum_{j=1}^10 s^(j-1)/(2j+1)
    w=x+lo(y,N-x)
    C=0
    for j in range(10,0,-1):
        C=N//(2*j+1)+lo(C,w)
    if 5*min(abs(r),abs(R))>=14*D and r*R>0 and 275*lo(C,x)>=196*N:
        return True
    # quadratic on H=±[0,14/5]. at H=0 use the common denominator m+ell^2.
    if 275*m <= hi(M+Q,196*N-275*lo(C,x)):
        return False
    for h in [14,-14]:
        g,G=sorted([d*h,D*h])
        u,U=5*r-G,5*R-g
        t,T=sorted([l*h,L*h])
        v,V=5*m-T,5*M-t
        b=product(r,R,u,U)[0]
        if product(m,M,v,V)[0]+lo(C,product(n,P,b,b)[0])>=0:
            continue
        # determinant divided by C m (m+ell^2)
        if lo(C,275*wedge-hi(P,square(u,U)[1]))<=square(v,V)[1]:
            return False
    return True

def verify():
    cut=3*N//8
    for mode in [True,False]:
        stack=[(cut if mode else 0,N if mode else cut,-N,N,0)]
        stat=Counter()
        while stack:
            d,D,r,R,k=stack.pop()
            if test(d,D,r,R,mode):
                stat[k]+=1
            elif k>58:
                raise ArithmeticError((mode,d/N,D/N,r/N,R/N))
            elif 3*(D-d)>=R-r:
                t=(d+D)//2
                stack.extend([(d,t,r,R,k+1),(t,D,r,R,k+1)])
            else:
                t=(r+R)//2
                stack.extend([(d,D,r,t,k+1),(d,D,t,R,k+1)])
        print('far' if mode else 'near','boxes',stat.total(),'depth',max(stat))
    print('TILTED BOB VERIFIED')
if __name__=='__main__':
    verify()
