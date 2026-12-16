"""Independent integer checks for the two binary partitions theorem.

All intervals in multiples of 2^-56. Uses a separate geometry bound,
Bernstein subdivision of the penalty, and a polynomial check after
clearing the power-series denominator. No input tables or dependencies.
"""
from math import isqrt, comb
from fractions import Fraction as F
S=1<<56

def down(a,b):return a*b//S
def up(a,b):return -down(-a,b)
def div(a,b):
    assert b>0
    return S*a//b
def ceil(a,b):return -div(-a,b)
def mn(a,b):return max(0,a,-b)
def mx(a,b):return max(-a,b)
def low2(a,b):return down(mn(a,b),mn(a,b))
def high2(a,b):return up(mx(a,b),mx(a,b))
def product(a,b,c,d):
    m=(a*c,a*d,b*c,b*d)
    return min(m)//S,-(-max(m)//S)
def var(a,b):return min(down(a,S-a),down(b,S-b))

def cover(rect,weights,f):
    cells=[(rect,0)]; n=depth=0
    while cells:
        box,d=cells.pop()
        if f(*box):
            depth=max(depth,d);n+=1;continue
        j=max(range(len(weights)),key=lambda i:weights[i]*(box[2*i+1]-box[2*i]))*2
        mid=(box[j]+box[j+1])//2
        if mid<=box[j] or d>100:raise ValueError(tuple(x/S for x in box))
        for k in (j,j+1):cells.append((box[:k]+(mid,)+box[k+1:],d+1))
    return n,depth

def bernstein(x,y,z,n=7):
    # x(1-t)^2+2yt(1-t)+zt^2, 0<t<=1. For t=0 the caller
    # also tests the sign if the point may be attained.
    if x<0 or z<=0:return False
    if y>=0:return True
    if n==0:return False
    s=x+2*y+z
    return bernstein(4*x,2*(x+y),s,n-1) and bernstein(s,2*(y+z),4*z,n-1)

def penalty(a,b,l,m,p,q,n,na,db,C,lo_d,hi_d,r,s):
    # Unscaled C_i, min C0,C2,C3 and max C1.
    i=down(n,db)
    f=low2(lo_d,hi_d)-na  # lower bound d^2 - lambda_D lambda_F
    j=down(div(a,S-a) if f>=0 else ceil(b,S-b),
           down(S-m if f>=0 else S-l,f))
    k=down(down(r,r),down(S-p,down(S-m,div(s,S-a))))
    return i,C,j,k

def cap(v,x,y,p=0,q=1):
    i,h,j,k=v
    return x*(q*i+p*j)>y*(q*h-p*k)
def all_penalties(v,upper=False):
    i,h,j,k=v
    # Check in w: 3w/(1+34w/5) up to the cap w=215/1538.
    # (1+19w/5)((1+w)i+w j) - 3w ((1+w)h-w k).
    A=5*i;B=24*i+5*j-15*h;D=19*(i+j)-15*h+15*k
    e=49*1538 if upper else 0
    f=215*500
    g=1538*500
    x=2*(A*g*g+B*g*e+D*e*e)
    y=2*(A*g*g+D*e*f)+B*g*(e+f)
    z=2*(A*g*g+B*g*f+D*f*f)
    if upper and x<=0:return False
    return bernstein(x,y,z)

def geometry(a,A,b,B,l,L):
    # l,L are bounds on the plane probability.
    u,U=a+3*b-2*S,A+3*B-2*S
    v,V=3*a+b-2*S,3*A+B-2*S
    z,Z=2*a-S,2*A-S
    r=low2(z,Z)+low2(u,U)//2
    if r>S:return True
    e=S+4*r//15
    E=S+ceil(4*min(S,high2(z,Z)+(high2(u,U)+1)//2),15*S)
    da=down(e,low2(u,U))//24;db=down(e,low2(v,V))//24
    DA=(up(E,high2(u,U))+23)//24;DB=(up(E,high2(v,V))+23)//24
    t,T=product(*product(u,U,v,V),e,E)
    t=t//24;T=(T+23)//24
    # The first three terms of D are multi-affine.
    low=min(3*S*S*(x+y)-2*S**3-6*L*x*y for x in (a,A) for y in (b,B))
    high=max(3*S*S*(x+y)-2*S**3-6*l*x*y for x in (a,A) for y in (b,B))
    d=low//(6*S*S)+t;D=-(-high//(6*S*S))+T
    h=high2(d,D)-down(da,db)
    if h<=0:return True
    n=min(down(x,S-up(L,x)) for x in (a,A))
    m=min(down(x,S-up(L,x)) for x in (b,B))
    if 157*max(down(n,db),down(m,da))>43*h:return True
    p,P=down(a,l),up(A,L);q,Q=down(b,l),up(B,L)
    if d<0:
        if p*16<5*S or P*16>11*S or n<=0:return False
        x=product(u,U,S-2*Q,S-2*q)[0]
        y=product(*product(z,Z,v,V),e,E)[1]
        f=product(*product(u,U,S-2*P,S-2*p),d,D)[1]
        # arithmetic with a separate upper bound on A
        big=min(A,up(A,S-p))
        r0=4*S//3+x-(y+2)//3-ceil(f,n if f>=0 else big)
        if r0<=0:return False
        z0=down(isqrt(S*var(p,P)),r0)+down(isqrt(S*(down(2*e,n)//3)),mn(v,V))
        if 25*z0*z0<=8*196*d*d:return False
    if D<=0:return True
    dl=(3*(b-A)+2*S)//6-T;du=(3*(B-a)+2*S+5)//6-t
    # R in the first direction, Q in the second
    w=penalty(a,A,l,L,P,Q,n,up(DA,DB),db,h,dl,du,b,da)
    if all_penalties(w):return True
    if 25*Q>S or not cap(w,157,43,3,23):return False
    dl=(3*(a-B)+2*S)//6-T;du=(3*(A-b)+2*S+5)//6-t
    x=penalty(b,B,l,L,Q,P,m,up(DA,DB),da,h,dl,du,a,db)
    if not cap(x,17,3) or not cap(x,157,43,13,193):return False
    return all_penalties(w,True) or (cap(x,33,7) and cap(x,157,43,4,69))
def bob():
    low=S//4096
    print("Bob",cover((low,S-low,low,S-low,0,S),(9,10,3),geometry),flush=True)

def verify_base():
    # s in [0,43/50]. Substitute d_+ for d, where d_+ is the
    # upper bound from thirteen consecutive terms. Clear its denominator.
    from sympy import Symbol,Poly
    s=Symbol("s")
    a=sum(F(1,2*i+3)*s**i for i in range(13))
    d=(s-2)*a+1
    b=(1-s)**2*a-(1-s)*(1-s/5)*d
    c=2*(1-s)*a-(F(28,15)+4*s/5)*d
    e=a+19*d/20
    def prove(P,l,h):
        coeff=[F(v) for v in Poly(P,s).all_coeffs()[::-1]]
        n=len(coeff)-1
        p=[sum(v*comb(i,k)*l**(i-k) for i,v in enumerate(coeff) if i>=k)
           *(h-l)**k for k in range(n+1)]
        B=[sum(p[k]*F(comb(i,k),comb(n,k)) for k in range(i+1)) for i in range(n+1)]
        def split(b):
            if min(b)>=0 and b[-1]>0:return 1
            if b[-1]<=0 or b[0]<0:raise ArithmeticError(b[:2])
            left=[b[0]];right=[b[-1]]
            while len(b)>1:
                b=[(x+y)/2 for x,y in zip(b,b[1:])]
                left.append(b[0]);right.append(b[-1])
            return split(left)+split(right[::-1])
        return split(B)
    cut=F(11,100);edge=F(43,50)
    print("Bernstein base",prove(d,0,edge),prove(b,0,edge),prove(c,0,cut),
          prove(4*b*e-c**2,cut,edge),flush=True)

def curvature(s,S1,p,P):
    if p>S1:return True
    P=min(P,S1);q=max(0,s-P);Q=S1-p
    A=B=0
    for i in range(42,-1,-1):
        A=down(A,s)+S//(2*i+3)
        B=down(B,s)+2*S//((2*i+1)*(2*i+3))
    D=s-2*S+ceil(S,A)
    if D<=0:return True
    G=ceil(D,down(S-P,S-P+down(q,D)))
    H=down(S-Q,B)
    e=(s+p)//2;E=(S1+P+1)//2
    h=down(S-E,S-(E+4)//5)
    h1=up(S-e,S-e//5)
    j=ceil(up(P,(6*S-2*e+4)//5),h+down(q,(3*S-E)//5))
    denom=up(S-H,up(S-q,S-s))
    for m in (4,5):
        dist=max(0,H-up((m*j+4)//5,S-H))
        sub=div(down(dist,dist),denom)
        if G<=sub:continue
        if m==4:upper=S
        else:
            extra=ceil(up(P,(6*S-2*e+4)//5),50*h)
            upper=up(h1,up(S+extra,S+extra))
        if up(G-sub,upper+(34*Q+14)//15)>=S:return False
    return True

def decreasing(a,b,z,Z,high):
    # Use x^2 directly. No cap is needed below z=1/10.
    if 10*Z<=S:c=ceil(11*Z,10*(S-b))
    elif 10*z>S and 25*Z<=16*S:
        y=10*S+15*z+3*down(z,z)
        t=25*S-up(b,16*S-10*z)
        c=min(ceil(43,200),ceil(375*Z,2*down(y,t)))
    elif 10*z<=S:
        if 10*Z>2*S:return False
        c=max(ceil(11*S,100*(S-b)),ceil(3*Z,4*down(S+3*z//2,S-up(16*S//25+1,b))))
    else:c=ceil(43,200)
    F=25*S+down(45*S+31*a+21*down(z,z),down(z,z))
    inc=ceil(5*up(5*S+b,up(Z,Z)),down(S-b,F))
    c=max(c,min(ceil(43,200),inc))
    r=max(25*z-S,0)//24
    e=a+down(r,r)//2
    w=div(5*down(r,r),3*up(S-e,5*S-e))
    return 40*c<7*S+26*w if high else 20*c<3*S+18*w

def curves():
    verify_base()
    print("Stationary curvature",cover((0,ceil(43,50),0,ceil(43,50)),(3,2),curvature))
    for high in [False,True]:
        p=ceil(9,25) if high else S//4
        print("Decrease",high,cover((0,p,0,S),(2,5),lambda *a:decreasing(*a,high)))

if __name__=='__main__':
    curves()
    bob()
