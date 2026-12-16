"""Integer verifier of the directional bounds on the qubit defect.
No data files. Outward rounding uses integer multiples of 2^-48.
"""
from functools import lru_cache
from math import isqrt, prod

N=1<<48

def mul(*x):
    return prod(x) >> (48*(len(x)-1))

def up(*x):
    return -mul(-x[0],*x[1:])

def div(x,y):
    assert y>0
    return N*x//y

def ceil(x,y):
    return -div(-x,y)

CAP=ceil(43,200)
EDGE=ceil(43,50)
MAX=ceil(256,625)
CUT=N//10

# A scalar T enclosure, including the geometric tail.
def T_enclosure(s):
    left=0
    right=ceil(N,203*(N-s))
    for i in range(100,-1,-1):
        left=N//(2*i+1)+mul(s,left)
        right=(N+2*i)//(2*i+1)+up(s,right)
    return left,right

def zfun(s):
    # Z(s) = (1-(1-s)T(s))/s, monotone.
    y=0
    for i in range(32,-1,-1):
        y=(2*N)//((2*i+1)*(2*i+3))+mul(y,s)
    return y

def d_upper(s,tl):
    return (s+ceil(s,tl-N)-2*N) if s else N

def base():
    t,u=T_enclosure(EDGE)
    h=43*N//50
    assert d_upper(h,T_enclosure(h)[0])<0
    # Z(.86)<.88 by the lower bound for T.
    assert ceil(N-mul(N-EDGE,t),h)<22*N//25
    assert div(h-MAX,up(EDGE,N-MAX))>22*N//25
    # D(s) <= 4*.215*(1-s)/(1-.215*(1-s))^2.
    for i in range(4096):
        lo=i*N//4096
        if lo>EDGE:break
        hi=lo+N//4096
        d=d_upper(lo,T_enclosure(lo)[0])
        k=43*(N-hi)//200
        assert d<=div(4*k,up(N-k,N-k))
    # Small z coefficient (0 <= a <= .41).
    for i in range(256):
        a=i*N//256
        if a>MAX:break
        A=a+N//256
        v=ceil(3*A,5*(99*N//100-A))
        u=ceil(N+v,9801*N//10000)
        assert up(EDGE,N+(A+4)//5,N-a,u,u)<121*N//100
    print('Curvature cap, radial boundary and small z verified',flush=True)

def increasing():
    # On M<=43/200 and p+q<=43/50, along a stationary curve
    # dM/dp<0. Compare after multiplying by positive denominators.
    stack=[(0,EDGE,0,MAX,0)]
    nodes=depth=0
    while stack:
        p,P,q,Q,i=stack.pop()
        if p+q<=EDGE:
            R=25*N+up(45*N+31*P+21*Q,Q)
            if 1000*mul(5*N+p,q)<=43*up(N-p,R):
                Z=mul(zfun(p+q),N-Q)
                A=mul(25*N-21*up(Q,Q),Z)
                B=up(P,N-Z,up(ceil(N,N-P)+ceil(N,5*N+p),R)-31*q)
                if A<=B:
                    if i>=32:raise ArithmeticError(('stationary curve',p,P,q,Q))
                    if P-p>=Q-q:
                        m=(p+P)//2
                        stack.extend([(p,m,q,Q,i+1),(m,P,q,Q,i+1)])
                    else:
                        m=(q+Q)//2
                        stack.extend([(p,P,q,m,i+1),(p,P,m,Q,i+1)])
                    continue
        nodes+=1
        depth=max(i,depth)
    print('Increasing-coordinate comparison',nodes,'depth',depth,flush=True)
    return nodes


# Tabulate scalar T on the 1/K grid. The upper index on W may
# exceed the physical edge by two grid spacings.
K=4096
R=192
step=N//K
last=(K*43)//50+3
E=[T_enclosure(i*step) for i in range(last+1)]
DL=[max(0,d_upper(i*step,E[i][0])) for i in range(last+1)]
roots=[isqrt(i*step*N) for i in range(last+1)]

@lru_cache(maxsize=131072)
def quotient(i,j,high):
    # W(i/K,j/K), using differences of the scalar enclosures.
    a,b=E[j]
    if i:
        c,d=E[i+j]
        return ceil(d-a,i*step) if high else div(c-b,i*step)
    if j:
        return (ceil(ceil(N,N-step*j)-a,2*step*j) if high else
                div(div(N,N-step*j)-b,2*step*j))
    return (N+2)//3 if high else N//3

@lru_cache(maxsize=262144)
def solve(i,r2,J,lower):
    # First argument is rounded up on the lower search and down
    # on the upper search. No monotonicity of numerical rounding
    # is presumed, only monotonicity of the true function.
    l,h=0,last-i
    while h-l>1:
        j=(l+h)//2
        if lower:
            v=up(r2,roots[j]+1,quotient(i,j,True))
            if v<J:l=j
            else:h=j
        else:
            v=mul(r2,roots[j],quotient(i,j,False))
            if v>J:h=j
            else:l=j
    return l if lower else h

@lru_cache(maxsize=32768)
def rhs(a,z,high):
    if high:
        return up(z,quotient((a+step-1)//step,(up(z,z)+step-1)//step,True))
    return mul(z,quotient(a//step,mul(z,z)//step,False))

def l_test(a,A,z,Z):
    # a=x^2, z monotone. Endpoints are closed.
    t=10*N+15*z+3*up(z,z)
    v=25*N-mul(16*N-10*z,a)
    goal=div(750*z,4*up(t,v))
    if goal>=CAP:return True
    lo=rhs(a,z,False)
    hi=rhs(A,Z,True)
    mass=moment=0
    for k in range(1,R+1):
        i=R-k
        r=i*i*N//(R*R)
        h=((i+1)**2*N+R*R-1)//(R*R)
        p=mul(a,r)//step
        P=(up(A,h)+step-1)//step
        q=solve(P,h,lo,True)
        Q=solve(p,r,hi,False)
        # Conditional on t^2+Y^2<=.86. Otherwise curvature is nonpositive.
        if q>Q or p+q>last:
            g=0
        else:
            u=up(Q*step,DL[p+q])
            f=N-P*step
            g=min(CAP,ceil(u,mul(f,f+u)))
        mass+=g
        moment+=(2*k-1)*g
        # At the nodes and the middle Bernstein coefficient of every
        # quadratic piece of the integral remainder.
        if 2*k*mass-moment>goal*k*k:return False
        if (2*k-1)*mass-moment>goal*k*(k-1):return False
    return True

def decreasing():
    stack=[(0,MAX,CUT,ceil(16,25),0)]
    nodes=depth=0
    while stack:
        a,A,z,Z,k=stack.pop()
        if l_test(a,A,z,Z):
            nodes+=1
            depth=max(k,depth)
            continue
        if k>=28:raise ArithmeticError(('decreasing',a/N,A/N,z/N,Z/N))
        if A-a>=4*(Z-z):
            v=(a+A)//2
            stack.extend([(a,v,z,Z,k+1),(v,A,z,Z,k+1)])
        else:
            v=(z+Z)//2
            stack.extend([(a,A,z,v,k+1),(a,A,v,Z,k+1)])
    print('Decreasing-coordinate comparison',nodes,'depth',depth,flush=True)
    return nodes

def verify():
    base()
    increasing()
    decreasing()
    print('RARE QUBIT CURVATURE VERIFIED')

if __name__=='__main__':
    verify()
