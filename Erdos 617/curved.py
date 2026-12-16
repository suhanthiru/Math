"""Integer checks for curved.md. All arithmetic uses outward rounding."""
from math import isqrt

S = 9_600_000_000
N, M, K = 24, 20, 150


def up(n,d):
    if d<=0: raise ArithmeticError("denominator")
    return -(-n//d)


def root(n):
    return isqrt(n)+1


def single_check(data,theta,T,j):
    lower,upper=0,10**6
    for l,b,o,g,d in data:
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


def interval(data,theta,T,P,j,left,right,bins=16):
    # z ranges over this subinterval of [0,T]. Round intervals outward.
    # Trying the midpoint of each feasible alpha interval bounds the
    # number of sweeps. Multipliers are integer multiples of 1/4096.
    p,q = 2*(left*T//bins),2*up(right*T,bins)
    basis=4096
    bound=P*j//M*S
    # C + B*a <= A*nu
    conditions=[(0,0,1),(0,-1,-1)]
    for l,b,o,g,d in data:
        for y in ((p,q,d) if p<d<q else (p,q)):
            z=up(y*y*g,2*S)
            A=bound-max(y,d)*o
            C=(b*y+z-theta*P*(S//1000))*basis
            B=P*S-l*y+z-max(0,d-y)*o
            conditions.append((C,B,A))
    lo,hi=0,8*basis
    while lo<=hi:
        a=(lo+hi)//2
        lower,upper=0,a
        below=(0,0,1)
        above=(0,-1,-1)
        for c,b,d in conditions:
            value=c+b*a
            if d>0 and value>lower*d:
                lower=up(value,d)
                below=c,b,d
            elif d<0 and value>upper*d:
                upper=value//d
                above=c,b,d
            elif not d and value>0:
                slope=b
                break
            if lower>upper:
                slope=below[1]*(-above[2])+above[1]*below[2]
                break
        else:
            return True
        if slope>0:hi=a-1
        elif slope<0:lo=a+1
        else:break
    if left+1>=right:return False
    middle=(left+right)//2
    return (interval(data,theta,T,P,j,left,middle,bins) and
            interval(data,theta,T,P,j,middle,right,bins))


def box(U,i,j):
    P=(i+1)*U//N
    pl=i*U//N
    X0=U-S//400
    E=U-pl
    # Cost function divided by X is .105 + .825 X + 11 X^2
    def scale(x,y=0):
        return (105*S*S+825*S*(x+y)+11000*(x*x+x*y+y*y))
    e=E+up(E*scale(E),1000*S*S)
    theta=scale(X0,max(0,X0-P))//(S*S)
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
            if (j+1)*10<=3*M:
                g=up(149*S-140*isqrt(max(0,2*p-h)*S*S//(2*p)),100)
            if g<0:raise ArithmeticError("negative tangent")
            data.append((l,q,o,g,max(0,2*p-h)))
    if single_check(data,theta,T,j):return 0
    if interval(data,theta,T,P,j,0,32,32):return 1
    return -1


def check(U,i,j,depth=0):
    global N, M, K
    if U%(N*M) or S%1000:
        raise ArithmeticError("scale")
    status=box(U,i,j)
    if status>=0:
        return 1,status,0
    if depth>=3:
        raise ArithmeticError("unresolved",U,i,j,depth)
    N*=2
    M*=2
    K*=2
    out=[1,0,1]
    try:
        for ii in (2*i,2*i+1):
            for jj in (2*j,2*j+1):
                sub=check(U,ii,jj,depth+1)
                out=[x+y for x,y in zip(out,sub)]
    finally:
        N//=2
        M//=2
        K//=2
    return out


def verify():
    totals=[0,0,0]
    for u in range(9,67):
        U=u*S//400
        for i in range(N):
            for j in range(M):
                result=check(U,i,j)
                totals=[x+y for x,y in zip(totals,result)]
        print("through",u,"/ 400",totals,flush=True)
    print("Passed, boxes, interval checks, subdivisions =", totals)


if __name__=="__main__":
    verify()

