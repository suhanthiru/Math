"""Independent finite arithmetic for the two tight links inequality.
Atoms combine two set partitions of a balanced three-class base. No numerical LP.
"""
from itertools import combinations,combinations_with_replacement,product
from fractions import Fraction as F
from collections import Counter
from functools import cache
if not __debug__:raise RuntimeError("Assertions required")
def atomlist(left,right):
    return [(p,i,j) for p,i,j in product(range(3),range(2),range(2))
            if ((p-left)%3!=2 or i) and ((p-right)%3!=2 or j)]
def role(t,side,k):
    return (t[0]-k)%3,t[side]
def edge(t,u,side,k):
    a,i=role(t,side,k);b,j=role(u,side,k)
    if a==b:return not (i and j)
    if (b+1)%3==a:a,i,b,j=b,j,a,i
    assert b==(a+1)%3
    return (i and not j) if a==0 else i if a==1 else True
def solve(cols):
    n=len(cols)
    A=[[F(t[i]) for t in cols]+[F(1)] for i in range(5)]
    for j in range(n):
        r=next((r for r in range(j,5) if A[r][j]),None)
        if r is None:return
        A[j],A[r]=A[r],A[j]
        A[j]=[x/A[j][j] for x in A[j]]
        for r in range(5):
            if r!=j and A[r][j]:
                A[r]=[x-A[r][j]*y for x,y in zip(A[r],A[j])]
    v=[s[n] for s in A]
    if any(v[n:]) or min(v[:n])<=0:return
    return v[:n]
def test(p,q):
    atoms=atomlist(p,q)
    cols=[]
    for x in atoms:
        cols.append([x[0]==i for i in range(3)]+[role(x,s,k)[0]!=2 and role(x,s,k)[1] for s,k in ((1,p),(2,q))])
    def common(x,y):return edge(x,y,1,p) and edge(x,y,2,q)
    n=len(atoms)
    count=Counter()
    best=0
    # An optimum of the atom program has independent columns on its
    # positive support. There are three part sums and two split sums.
    for r in range(1,6):
        for S in combinations(range(n),r):
            v=solve([cols[i] for i in S])
            if not v:continue
            count['bases']+=1
            X=[atoms[i] for i in S]
            bonus=sum(w for x,w in zip(X,v) if common(x,x))
            for mask in range(1<<r):
                W=[i for i in range(r) if mask>>i&1]
                if any(common(X[i],X[j]) for i,j in combinations_with_replacement(W,2)):continue
                val=bonus+sum(v[i] for i in W)
                count['tests']+=1
                assert val<=2,(p,q,X,W,v)
                best=max(best,val)
    assert best==2
    print('phases',p,q,'atoms',n,'bases',count['bases'],'independent sets',count['tests'],'maximum',best)
def profile_check():
    # The order-two tangent argument forces all three successor maps between
    # the nonloops to be bijective if one part has two nonloops. We test
    # the bound for the only remaining case (two per part, odd swap).
    # With masses (u_i +/- v_i)/2 the gain, times 2, is the expression below.
    points=[(0,0,0,0,0,0)]+[tuple(1*(j==a)+1*(j==b) for j in range(6)) for a,b in combinations_with_replacement(range(6),2)]
    for x in points:
        m=[x[2*i:2*i+2] for i in range(3)]
        u=[a+b for a,b in m];v=[a-b for a,b in m]
        cross=sum(m[i][j]*m[(i+1)%3][j^(i==2)] for i,j in product(range(3),range(2)))
        g=2*cross-sum(a*a for a in x)
        expression=2*sum(u[i]*u[(i+1)%3] for i in range(3))-sum(a*a for a in u)-(v[0]-v[1]+v[2])**2
        assert 2*g==expression
    print("Checked the odd-swap identity on a determining set of quadratic inputs.")
if __name__=='__main__':
    profile_check()
    for p in range(3):test(0,p)
