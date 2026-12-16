"""Independent coefficient audit of Appendix B and a primitive 3-step witness.

This checker uses only the standard library. The right side of the schedule
inequality, the original expression of Zhang--Jiang (normalized by 2/L),
and the telescoped formula are evaluated separately. Polarization checks
the Gram coefficients and the complete set of function-value coefficients.
"""
from fractions import Fraction as Q
import json
from pathlib import Path


def data(h,k):
    A=[Q(1)]
    for step in h:
        assert step>=0 and 1-k*step>0
        A.append(A[-1]/(1-k*step))
    weights=[a*z for a,z in zip(A[1:],h,strict=True)]
    s=sum(weights,Q(0))
    assert A[-1]==1+k*s
    return A,weights,s


def slack(h,k,v,f,dual=None):
    n=len(h)
    A,w,s=data(h,k)
    e=v[1:]
    x=[v[0]]
    for i in range(n):
        x.append(x[-1]-h[i]*e[i])
    J=[y*y-2*b-(y-u)**2/(1-k) for y,u,b in zip(x,e,f,strict=True)]
    B=x[0]**2-(1-k)*sum(w[i]*J[i] for i in range(n))
    B-=A[n]*x[n]**2+2*(1-k)*s*f[n]+s*(s+1)*e[n]**2
    # Zhang and Jiang, Definition 2, using their signs and indexing.
    u=[f[i]-e[i]*x[i]+e[i]**2/2+k*(e[i]-x[i])**2/(2*(1-k)) for i in range(n+1)]
    original=x[0]**2+2*(1-k)*sum(w[i]*u[i] for i in range(n))
    original+=2*k*s*u[n]-2*s*f[n]-x[n]**2-s*(s+1)*e[n]**2
    original-=k*s*(e[n]-x[n])**2/(1-k)
    telescoped=sum(w[i]*(2*(1-k)*(f[i]-f[n])-(h[i]-1)*e[i]**2)
                   for i in range(n))-s*(1+s)*e[n]**2
    assert B==original==telescoped
    if dual is not None:
        for i,j,value in dual["weights"]:
            coeff=Q(value)
            assert coeff>0 and i!=j and 0<=i<=n and 0<=j<=n
            diff,gdiff=x[i]-x[j],e[i]-e[j]
            B-=coeff*(2*(f[i]-f[j]-e[j]*diff)-k*diff**2-(gdiff-k*diff)**2/(1-k))
        for value,row in dual["squares"]:
            coeff=Q(value)
            assert coeff>0 and len(row)==n+1
            B-=coeff*sum(Q(a)*b for a,b in zip(row,e,strict=True))**2
        assert B==0


def coefficients(h,k,dual=None):
    m=len(h)+2
    zero=[Q(0)]*m
    unit=[[Q(i==j) for i in range(m)] for j in range(m)]
    for f in unit[1:]:
        slack(h,k,zero,f[1:],dual)
    for i,row in enumerate(unit):
        for j in range(i+1):
            slack(h,k,[a+b for a,b in zip(row,unit[j],strict=True)],zero[1:],dual)
    # e_i+e_i tests the diagonal at 2 e_i. The off-diagonals then follow.
    return (m-1)+m*(m+1)//2


def huber(h,k,tail):
    # Every point is generated from an arbitrary permitted (s,z).
    n=len(h)
    _,_,sigma=data(h,k)
    beta=k/(1-k)
    a=1+sigma
    z=tail
    s=(1-z)/a
    tau=s-beta*z
    assert 0<=tau<=s and 0<=z
    x=Q(1)
    G,F=[],[]
    for i in range(n+1):
        g=x-(1-k)*max(Q(0),x-tau)
        f=x*x/2-(1-k)*max(Q(0),x-tau)**2/2
        G.append(g)
        F.append(f)
        if i<n:
            x-=h[i]*g
    assert x==s+z and g==s and 2*f==s*s+2*s*z-beta*z*z
    return G,F


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    dual=json.loads(Path("results/primitive.json").read_text(encoding="utf-8-sig"))
    h=list(map(Q,dual["steps"]))
    k=Q(dual["kappa"])
    constant=[Q(4,3)]*3
    assert k==Q(1,4) and h==[Q(52,45),Q(53,32),Q(52,45)]
    assert data(h,k)[2]==data(constant,k)[2]==Q(19,2)
    assert coefficients(h,k,dual)==19
    # Check the connecting step in Zhang--Jiang Theorem 3.6 for identical blocks.
    s=data([h[0]],k)[2]
    assert s==Q(13,8)
    t=(1+k*s)/(1-k)
    root=(h[1]-1)/(1+s)+t
    assert root>0 and root**2==1+t*t
    assert abs(1-h[0])*(1+s)<=1
    runs=0
    for tail in [Q(i,144) for i in range(33)]+[Q(38,227)]:
        U,V=huber(h,k,tail)
        X,Y=huber(constant,k,tail)
        assert (U[-1],V[-1])==(X[-1],Y[-1])
        slack(h,k,[Q(1)]+U,V,dual)
        runs+=1
    cases,total=0,0
    for ratio in [Q(-3),Q(-1,4),Q(0),Q(1,4),Q(2,3),Q(999,1000)]:
        for n in (0,1,2,3,5):
            for step in [Q(0),Q(1,3),Q(1),Q(4,3),Q(2),Q(3)]:
                if 1-step*ratio<=0:
                    continue
                total+=coefficients([step]*n,ratio)
                cases+=1
    print("Appendix B identities:",cases,"constant schedules,",total,"coefficient checks.")
    print("Nonconstant primitive certificate: 19 coefficients, 7 ordered slacks, 2 squares.")
    print("Identical terminal pairs for",runs,"choices on the two schedules.")


if __name__=="__main__":
    main()
