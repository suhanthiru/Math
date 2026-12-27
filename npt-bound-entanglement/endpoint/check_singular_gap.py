"""Exact local checks and deterministic integer regression cases.

No packages required. This checks the local matrices and examples, not
the quantifiers of the proof in singular-gap.md.
"""
from fractions import Fraction as F
from itertools import product
from random import Random


def rank_psd(M):
    A=[list(map(F,row)) for row in M]
    n=len(A)
    assert all(A[i][j]==A[j][i] for i,j in product(range(n),repeat=2))
    r=0
    for i in range(n):
        x=A[i][i]
        if not x:
            assert not any(A[i][i:])
            continue
        assert x>0
        r+=1
        for j,k in product(range(i+1,n),repeat=2):
            A[j][k]-=A[i][j]*A[i][k]/x
    return r


def local(reverse):
    E=list(product(range(3),repeat=2))
    def q(i,j):
        if reverse:
            i,j=j,i
        return int(i==0 and j!=0)
    def eta(i,j):
        return int(i==j)*(1 if i==0 else -1)
    def kt(i,j,k,l):
        return 2*q(i,j)*int((i,j)==(k,l))+eta(i,j)*eta(k,l)
    def pm(i,j,k,l,s):
        return 2*int((i,j)==(k,l))-int((i,j)==(l,k))+s*kt(i,l,k,j)
    for s,r in [(-1,3),(1,9)]:
        M=[[pm(*a,*b,s) for b in E] for a in E]
        assert rank_psd(M)==r
    # The two saturated support types. A unitary on the plane takes v
    # to e_1 and its conjugate takes vbar to e_1 on the other side.
    for H in [[(0,j) for j in range(3)],[(0,1),(1,1)]]:
        if reverse:
            H=[(j,i) for i,j in H]
        for i,j in H:
            for k,l in E:
                assert pm(i,j,k,l,-1)==0
                if (k,l) in H:
                    assert kt(i,j,k,l)==(1+q(i,j))*int((i,j)==(k,l))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def outer(a,b):
    return [[x*y for y in b] for x in a]


def add(A,B,t=1):
    return [[x+t*y for x,y in zip(a,b)] for a,b in zip(A,B)]


def inner(A,B):
    return sum(dot(a,b) for a,b in zip(A,B))


def scaled_map(X,n,p=1,d=2):
    # d^n times M_{p/d}, ordered base-three indices
    D=len(X)
    assert D==3**n
    for i in range(n):
        h=3**i
        A=[[d*a for a in row] for row in X]
        rem=[j for j in range(D) if (j//h)%3==0]
        for j in rem:
            for k in rem:
                s=p*sum(X[j+h*b][k+h*b] for b in range(3))
                for b in range(3):
                    A[j+h*b][k+h*b]-=s
        X=A
    return X


def examples():
    r=Random(75)
    def vec(m):
        return [r.randint(-3,3) for _ in range(m)]
    n=4
    spectator=list(product(range(3),repeat=n-1))
    a=[int(i!=0 and j==0 and k!=0) for i,j,k in spectator]
    b=[int(i==0 and j!=0 and k==0) for i,j,k in spectator]
    x=[e*t for e,t in zip(a,vec(27))]
    w=[e*t for e,t in zip(b,vec(27))]
    assert dot(x,x)*dot(w,w)>0
    d=outer(x+[0]*54,w+[0]*54)
    f=outer([0]*27+x+[0]*27,[0]*27+w+[0]*27)
    g=outer([0]*54+x,[0]*54+w)
    C=add(d,f)
    T=scaled_map(C,n)
    assert inner(C,T)==0
    # X=A(C) has three identical singular components.
    assert add([[16*t for t in row] for row in C],T,-1)==[[16*t for t in row] for row in add(C,g)]
    # Rotate second dyad with rational unit coefficients 3/5,4/5.
    h=outer([0]*27+[3*t for t in x]+[4*t for t in x],
            [0]*27+[3*t for t in w]+[4*t for t in w])
    L=add(h,f,-25)
    assert scaled_map(L,n)==[[16*t for t in row] for row in L]
    cases=0
    for _ in range(6):
        u=[e*t for e,t in zip(a*3,vec(81))]
        v=[e*t for e,t in zip(b*3,vec(81))]
        y,z=vec(81),vec(81)
        uu,uy=dot(u,u),dot(u,y)
        y=[uu*t-uy*w for t,w in zip(y,u)]
        A,R=outer(u,v),outer(y,z)
        assert inner(A,R)==0
        for p,d0 in [(1,2),(499,1000),(1,3)]:
            M=scaled_map(A,n,p,d0)
            N=scaled_map(R,n,p,d0)
            assert inner(A,N)==inner(R,M)
            assert (d0-p)**2*inner(A,N)**2<=p*p*inner(A,M)*inner(R,N)
            cases+=1
    print('Integer dyad tests',cases,'and exact tied-truncation examples passed')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use Python without -O')
    local(False)
    local(True)
    print('Both orientations passed rational PSD, rank and compression checks')
    examples()
