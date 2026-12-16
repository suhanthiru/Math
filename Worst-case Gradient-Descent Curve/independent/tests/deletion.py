"""Check the star-to-terminal deletion proof against exact finite data.

The polynomial sign proof is in weights.py and reconstruct.py. This file
tests the complete dual identity on unrestricted data. It accounts for an
explicit nonzero algebraic correction when balance is not imposed. It also
checks the one-step decompositions symbolically and produces exact witnesses.
"""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from math import prod
import sys
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
sys.path.insert(0,str(Path(__file__).resolve().parent))
from stress import I,U,V,A,zero
from algebra import symbols

stats=Counter()


def verify(Z,p,r,q,t):
    n=len(Z)-1
    assert n>=2 and p<=1 and p+r>0 and 0<t<1 and q>t and q>=p and t>=r
    h,H,b,B=1+r,1+t,q+r,q+t
    edges=[(i,j) for i in range(n+1) for j in range(n+1) if i!=j]
    assert all(Z[i+1][0]==Z[i][0]-Z[i][1] for i in range(n))
    w=[q**(-j) for j in range(n+1)]
    S=[sum(w[1:j+1],Q(0)) for j in range(n+1)]
    a=[1+H*s for s in S]
    T=[t**(-i) for i in range(n+1)]
    f=[z[2] for z in Z]
    g=[z[1] for z in Z]
    turn=[(c-u)/(c+u) for c,u in zip(a,T)]
    # Leave the actual gap as a correction, to check the formulas also
    # with rational parameters off balance, where we expect no bound.
    balanced=a[n]==T[n]
    turn[n]=Q(0)
    M={}
    for j in range(1,n+1):
        L=a[j]-1
        R=T[j]-1
        if j<n:
            L-=turn[j]*(a[j+1]-1)
            R-=turn[j]*(T[j+1]-1)
        for i in range(j):
            z=prod(turn[i+1:j])/(2*H)
            M[i,j]=(1+T[i+1]-turn[i]*(1+T[i]))*L*z
            M[j,i]=(a[i+1]-1-turn[i]*(a[i]-1))*R*z
    assert set(M)==set(edges)
    var=Q(0)
    for j in range(1,n+1):
        before=var+(1+T[j])*V(t,Z[j-1],Z[j])
        var=turn[j]*before
    correction=(a[n]-T[n])*g[n]*(before-(a[n]+T[n])*g[n])/H
    hist=sum(w[i+1]*(2*B*(f[i]-f[n])-t*g[i]**2) for i in range(n))-S[n]*a[n]*g[n]**2
    assert hist==sum(M[i,j]*I(q,t,Z[i],Z[j]) for i,j in edges)+correction
    A0=1+h*S[n]
    lam=w[n]/B
    mu=lam*(t-r)/b
    omega=A0*(1-p)/((p+r)*h)
    v=V(r,Z[n],zero)
    U0=U(q,Z[n-2],Z[n-1])
    W=U(q,Z[n-1],Z[n])
    alpha=q*(q-r)*S[n-1]+b*(Q(1,2)-t)
    beta=(q-r)*S[n]+b/2-1
    target=(h*h*Z[0][0]**2-A0*A0*g[n]**2)/h
    # Collect the final weights without ever using I_{*n}.
    def triple(a0,a1,a2):
        return [Q(0)]*(n-2)+[a0,a1,a2]
    u=triple(-q/2,(1+q)/2,Q(1,2))
    d=triple(t,1-t,Q(-1))
    e=triple(Q(0),Q(1),Q(-1))
    star=[w[i+1]+lam*d[i]+mu*e[i] for i in range(n)]
    out=sum(star[i]*I(q,r,zero,Z[i]) for i in range(n))
    out+=A0/(p+r)*I(p,r,Z[n],zero)
    out+=omega*v*v+lam*(v-t*U0-W)**2+mu*((v-W)**2+alpha*U0**2+beta*W**2)
    for j in range(1,n-1):
        out+=mu*(q-r)*w[j]*S[j]/w[n]*U(q,Z[j-1],Z[j])**2
    for i,j in edges:
        coeff=M[i,j]-lam*u[i]*d[j]-(mu*e[j] if i==n else 0)
        if abs(i-j)==1:
            k=max(i,j)
            coeff+=mu*q*w[k]*S[k]/w[n]
        rem=M[i,j]
        if (i,j)==(n-2,n):
            rem-=lam*q/2
        elif (i,j)==(n,n-2):
            rem-=lam*t/2
        if balanced:
            assert coeff>=0 and rem>=0
        out+=coeff*I(q,r,Z[i],Z[j])+mu*b/w[n]*rem*U(q,Z[i],Z[j])**2
    assert target==out+b/B*correction
    if balanced:
        assert correction==0 and min(star)>=0 and min(omega,lam,mu,alpha,beta)>=0
        stats["balanced_decompositions"]+=1
    if correction:
        stats["nonzero_corrections"]+=1
    stats["full_decompositions"]+=1


def one_symbolic():
    p,r,x,g,k,f,F=symbols("p r x g k f F")
    b=p+r
    h=1+r
    m=1-p
    Z=(x,g,f)
    Y=(x-g,k,F)
    C=I(p,r,zero,Z)+I(p,r,Z,Y)+I(p,r,Y,zero)
    U0=U(p,Z,Y)
    V0=V(r,Z,Y)
    W=V(r,Y,zero)
    assert C==2*W*U(p,Z,zero)+2*V0*U0
    assert b*g==V0+U0
    assert h*U(p,Z,zero)==U0+p*V0-m*W
    # Check the scaled progress identity after multiplying by h p^2 b.
    assert b*(p*p*h*h*x*x-(p+h)**2*k*k)==(
        p*h*(p+h)*C+p*(2*h-b*p)*W**2-2*p*h*W*U0+h*(2*p-b*h)*U0**2)
    # Oscillating identity and determinant.
    a=h*(r*h-p*(1-r))
    c=h*r*r
    d=r*r*(h+m)
    assert b*(h*h*r*r*x*x-k*k)==(
        h*r*r*C+r*(1-r*r)*(I(p,r,Z,Y)+I(p,r,Y,Z))+a*V0**2+2*c*V0*W+d*W**2)
    assert a*d-c*c==h*r*r*(2*r*h-2*p+(1-r)*p*p)
    assert (2*h-b*p)*(2*p-b*h)-p*h==(p+h)*(-(1-r)*p**2+(1+r*r)*p-2*r*h)


def dot(x,y):
    return sum((a*b for a,b in zip(x,y)),Q(0))


def normsq(x):
    return dot(x,x)


def plus(x,y):
    return [a+b for a,b in zip(x,y)]


def mul(t,x):
    return [t*a for a in x]


def sub(x,y):
    return plus(x,mul(-1,y))


def inspect(p,r,x0,g0,g1):
    h=1+r
    b=p+r
    x1=sub(x0,g0)
    m=1-p
    f0=(h*normsq(x0)-normsq(sub(mul(h,x0),g0))/b)/2
    f1=(normsq(g1)+m*normsq(sub(mul(h,x1),g1))/b)/(2*h)
    X=[x0,x1,[Q(0)]*2]
    F=[f0,f1,Q(0)]
    G=[g0,g1,[Q(0)]*2]

    def slack(i,j):
        dx=sub(X[i],X[j])
        dg=sub(G[i],G[j])
        return b*(2*(F[i]-F[j]-dot(G[j],dx))-m*normsq(dx))-normsq(sub(dg,mul(m,dx)))

    vals={(i,j):slack(i,j) for i,j in product(range(3),repeat=2)}
    assert vals[0,2]>0>vals[2,1]
    assert all(v==0 for k,v in vals.items() if k not in ((0,2),(2,1)))
    lhs=normsq(g1)
    rhs=(h*max(p/(p+h),abs(r)))**2*normsq(x0)
    assert lhs>rhs and normsq(x0)>0
    return dict(x=X[:2],g=G[:2],F=F[:2],lhs=lhs,rhs=rhs,failed=vals[2,1])


def witness(p,r):
    assert p<=1 and p+r>0 and -1<r<=1
    h,b,m=1+r,p+r,1-p
    t=Q(1,2)
    left=p>0 and p/(p+h)>=abs(r)
    if left:
        a=2-b*p/h
        d=2-b*h/p
        assert a>=1
        neg=a*d-1<0
        if neg:
            k=1/a
            while not (d-k+a*t*t<0 and m*(k*k+t*t)<k):
                t/=2
            U0=[Q(1),Q(0)]
            V0=[Q(0),(m*(k*k+t*t)-k)/(p*t)]
            W=[k,t]
    else:
        assert r>0
        a=h*(r*h-p*(1-r))/b
        c=h*r*r/b
        d=r*r*(h+m)/b
        assert d>0
        neg=a*d-c*c<0
        assert neg==(2*r*h-2*p+(1-r)*p*p<0)
        if neg:
            assert p>0
            k=c/d
            while a-c*k+d*t*t>=0:
                t/=2
            V0=[Q(1),Q(0)]
            W=[-k,t]
            U0=[Q(0),(p*k+m*(k*k+t*t))/t]
    if not neg:
        stats["one_step_psd"]+=1
        return
    g0=mul(1/b,plus(U0,V0))
    g1=sub(mul(p,g0),U0)
    x0=mul(1/h,plus(plus(V0,W),g0))
    inspect(p,r,x0,g0,g1)
    stats["one_step_fail_left" if left else "one_step_fail_right"]+=1


def main():
    one_symbolic()
    for n,q in product((2,3,4,7,12),(Q(1,10),Q(1,2),Q(1),Q(5,4),Q(7))):
        t=q/(1+q)
        p0=min(Q(1),q)
        params=[(p0,t),(p0,Q(0)),(p0,-p0+Q(1,100)),(-t/2,t),(p0,t/2)]
        for p,r in params:
            for j in range(6):
                X=Q(2-j,5)
                Z=[]
                for i in range(n+1):
                    g=Q((i+j)**3-13*i-1,7+j)
                    f=Q((-1)**i*(3*j-i),2+i)
                    Z.append((X,g,f))
                    X-=g
                verify(Z,p,r,q,t)
    for k,h in product((Q(i,32) for i in range(32)),(Q(j,64) for j in range(1,129))):
        witness(1-k*h,h-1)
    for r in (Q(i,40) for i in range(1,17)):
        p=r*(1+r)/(1-r)
        assert p/(p+1+r)==r
        witness(p,r)
    for p,r in [(Q(1),Q(0)),(Q(2,3),Q(1,3)),(Q(2,3),Q(2,3))]:
        witness(p,r)
    demo=inspect(Q(2,3),Q(1,3),[Q(3,2),Q(2)],[Q(3,2),Q(5,3)],[Q(1),Q(-5,9)])
    assert (demo["lhs"],demo["rhs"])==(Q(106,81),Q(100,81))
    print(json.dumps(dict(tests=dict(stats),example=demo),indent=2,sort_keys=True,default=str))


if __name__=="__main__":
    main()
