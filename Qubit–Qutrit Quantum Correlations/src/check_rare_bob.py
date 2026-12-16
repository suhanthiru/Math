"""Exact dyadic bounds for the two opposite tests in the rare block.
Python standard library only. Each failed strict comparison subdivides.
"""
from functools import lru_cache
from collections import Counter
from math import prod
N = 1 << 64

def low(*x):
    return prod(x) >> (64*(len(x)-1))

def high(*x):
    return -low(-x[0],*x[1:])

def top(x,y):
    assert y>0
    return -((-N*x)//y)

def smin(x,y):
    assert x<=y
    return 0 if x<=0<=y else min(x*x,y*y)//N

@lru_cache(maxsize=65536)
def geometry(a,A,b,B):
    # q,r weights [a,A],[b,B]. Real Bloch disk. u and v are linear.
    u=a+3*b-2*N
    U=A+3*B-2*N
    v=3*a+b-2*N
    V=3*A+B-2*N
    lam=smin(u,U)//24
    nu=smin(v,V)//24
    if 3*lam>high(A,N-a) or 3*nu>high(B,N-b):
        return None
    # D=(a+b-2/3)/2+uv/24, D>0 is necessary for both tests to fail.
    g=(u*v,u*V,U*v,U*V)
    d=(a+b)//2-(N+2)//3+min(g)//(24*N)
    D=(A+B+1)//2-N//3-((-max(g))//(24*N))
    if D<=0:
        return None
    base=low(min(low(a,N-a),low(A,N-A)),nu)
    left=high(N-a,max(0,high(D,D)-low(lam,nu)))
    # Universal sufficient test with w=0 and l=43/200.
    if 157*base>43*left:
        return None
    biglam=-((-max(u*u,U*U))//(24*N))
    bignu=-((-max(v*v,V*V))//(24*N))
    common=high(A,biglam,bignu)
    y=low(a,smin(b-D,B-max(d,0)))-common
    j=low(lam,b,b)
    # S=(1-l)*base-l*left + W*((1-l)*y+l*j).
    return base,left,y,j

def divided(p,q):
    # lower bound on (T(p+q)-T(q))/p, including p=0
    y=z=0
    for i in range(12,0,-1):
        y=N//(2*i+1)+low(q,y)
        z=y+low(p+q,z)
    return z

CAP=top(43,200)
H=top(16,25)
CUT=top(1,10)

@lru_cache(maxsize=131072)
def alice(x,X,z,Z,mode):
    p,P=low(x,x),high(X,X)
    q,Q=low(z,z),high(Z,Z)
    if mode==0:
        l=top(11*Z,10*(N-P))
    elif mode==1:
        # z/(1+1.5z+.3z^2) increasing, and so is its quotient
        # by 1-.64*x^2+.4*z*x^2 on this square.
        t=10*N+15*Z+3*low(Z,Z)
        h=25*N-high(16*N-10*Z,P)
        l=top(750*Z,4*low(t,h))
    elif mode==2:
        r=25*N+low(45*N+31*p+21*q,q)
        M=top(5*(5*N+P),low(N-P,r))
        l=high(Q,M)
    else:
        l=CAP
    l=min(CAP,l)
    k=divided(q,p)
    w=low(q,k)
    W=N*w//(N+w)
    return l,W,((N*k//(N+high(Q,k)),M,Q) if mode==2 else None)

def ok(bob,ac):
    if bob is None:
        return True
    base,left,y,j=bob
    l,W,extra=ac
    if (N-l)*base>l*left:
        return True
    # It suffices to test the lower admissible W and the upper l.
    if (N-l)*base-l*left+low(W,(N-l)*y+l*j)>0:
        return True
    if extra is None:
        return False
    # Include x=0 limits (here z=original x after exchange).
    # Use W=w0*z^2 and l=M*z^2 even for a box touching zero.
    w0,M,Q=extra
    if high(M,Q)>CAP:
        return False
    # S=(1-l)*base+z^2*(w0*((1-l)*y+l*j)-M*left).
    v=low(w0,min(N*y,(N-l)*y+l*j))-M*left
    return v>0 or (N-l)*base+low(Q,min(0,v))>0

def prove(mode):
    # Initial dyadics enclose the indicated closed rational boxes.
    a=N//256
    data=[(0,H,0,CUT),(0,H,N//10,H),(0,0,16*N//25,H)]
    stack=[((a,N-a,a,N-a,*data[mode]),0)]
    count=Counter()
    depth=0
    while stack:
        box,d=stack.pop()
        a,A,b,B,x,X,z,Z=box
        if ok(geometry(a,A,b,B),alice(x,X,z,Z,mode if mode!=2 else 3)):
            count['q']+=1
        elif mode!=2 and ok(geometry(b,B,a,A),alice(z,Z,x,X,2)):
            count['r']+=1
        elif mode==2 and geometry(b,B,a,A) is None:
            count['other']+=1
        else:
            if d>=60:
                raise ArithmeticError(('uncovered',mode,d,[t/N for t in box]))
            spans=(100*(A-a),100*(B-b),35*(X-x),48*(Z-z))
            i=2*spans.index(max(spans))
            mid=(box[i]+box[i+1])//2
            if not box[i]<mid<box[i+1]:
                raise ArithmeticError('dyadic split')
            stack.extend([(box[:i]+(mid,)+box[i+1:],d+1),
                          (box[:i+1]+(mid,)+box[i+2:],d+1)])
            continue
        depth=max(depth,d)
    print('case',mode,'leaves',count.total(),dict(count),'depth',depth,flush=True)
    return count.total()

def verify():
    total=sum(prove(k) for k in [2,0,1])
    print('RARE BOB INTERVAL TESTS VERIFIED',total)

if __name__=='__main__':
    verify()
