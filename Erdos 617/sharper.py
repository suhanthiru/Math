"""Exact multiplier checks for the sharpened deletion lemma.

The table consists of (U,theta) in thousandths.
Only integer arithmetic and the standard library are used.
"""
from math import isqrt
from deletion import TABLE as BASIC_TABLE

S = 1_200_000_000
N, M, K = 24, 20, 100
NEW = (
    (18, 110), (20, 116), (22, 120), (25, 130), (28, 138), (30, 142),
    (32, 150), (35, 155), (38, 165), (40, 168), (42, 175), (45, 185),
    (48, 195), (50, 200), (52, 205), (55, 215), (58, 222), (60, 228),
    (62, 235), (65, 245), (68, 255), (70, 260), (72, 270), (75, 278),
    (78, 285), (80, 292), (85, 310), (90, 325), (95, 340), (100, 355),
    (105, 375), (110, 395), (115, 415), (120, 440), (125, 475), (130, 500),
    (140, 580),
)
TABLE = tuple(sorted(set(BASIC_TABLE).union(NEW)))


def up(n,d):
    if d<=0: raise ArithmeticError("denominator")
    return -(-n//d)


def root(n):
    return isqrt(n)+1


def single_check(data,theta,T,j):
    lower,upper=0,10**6
    for l,b,o,g in data:
        q=up(T*g,S)
        # Find a lambda in [0,1] in millionths.
        a=1000*j*(b+q)-theta*M*o
        c=M*(1000*(b+q)-theta*(l-q))*10**6
        if a>0:
            lower=max(lower,up(c,a))
        elif a<0:
            upper=min(upper,c//a)
        elif c>0:
            return False
        if lower>upper:return False
    return True


def interval(data,theta,T,P,j,left,right):
    # z ranges over this subinterval of [0,T]. Round intervals outward.
    points=left*T//8,up(right*T,8)
    F0=P*j//M
    for a in range(25):
        low,high=0,10**6*a
        c0=((25-a)*theta-1000*a)*P*(S//1000)
        for l,b,o,g in data:
            u=(25-a)*b-a*l
            for z in points:
                # 2*z*(u+25*z*g)-c0 <= v*(P*j/M-2*z*o)
                A=F0*S-2*z*o
                C=2*z*(u+up(25*z*g,S))-c0
                if A>0:
                    low=max(low,up(C*10**6,A))
                elif A<0:
                    high=min(high,C*10**6//A)
                elif C>0:
                    high=-1
            if low>high:break
        if low<=high:return True
    if left+1>=right:return False
    middle=(left+right)//2
    return (interval(data,theta,T,P,j,left,middle) and
            interval(data,theta,T,P,j,middle,right))


def box(U,theta,i,j):
    P=(i+1)*U//N
    pl=i*U//N
    e=(1000+theta)*(U-pl)//1000
    F=P*(j+1)//M
    s=root(S*(e+pl*(j+1)//M))
    p=(S-e)//2
    # T bounds (t/P_actual)*P/2.
    if p<=0 or p*p<=1172*P*(S//1000):
        raise ArithmeticError("size")
    T=up(S*P,p+isqrt(p*p-1172*P*(S//1000)))
    d=p-up(S*F,2*p)
    discr=d*d-up(S*P*(2*M-j),M)
    if d>0 and discr>=0:
        den=d+isqrt(discr)
        if 2*T<den:
            T=min(T,up(S*P*(2*M-j),2*M*den))
    data=[]
    for k in range(K+1):
        l=p+k*(2*S-p)//K
        h=p+up((k+1)*(2*S-p),K)
        mmax=h if h>=2*p else min(h,up(F*S,2*p-h))
        A=s if h>=2*S else up(2*S*e,2*S-h)
        b=min(s,mmax,up(A+root(A*A+4*F*S),2))
        m=min(l,mmax)
        other=b if not m else min(b,A+up(F*S,m))
        pivot=m if b<=A else min(m,up(F*S,b-A))
        for q,o in set(((0,0),(b,min(m,b)),(b,pivot),(other,m))):
            r_num=max(0,2*p-h)*(2*p*o+F*S)
            r_den=4*p*F*S
            sqrt_r=isqrt(S*S*r_num//r_den)
            g=up(521*S-440*sqrt_r,400)
            if g<0:raise ArithmeticError("negative tangent")
            data.append((l,q,o,g))
    if single_check(data,theta,T,j):return 0
    if interval(data,theta,T,P,j,0,8):return 1
    raise ArithmeticError("unresolved",U,theta,i,j)


def verify():
    if S%(2*N*10**6) or S%(M*N*1000):raise ArithmeticError("scale")
    count=split=0
    for u,theta in NEW:
        for i in range(N):
            for j in range(M):
                split+=box(S*u//1000,theta,i,j)
                count+=1
        print(u,theta,count,split,flush=True)
    print("Checked",len(NEW),"deletion bounds,",count,"boxes,",split,"interval checks.")


if __name__=="__main__":
    verify()
