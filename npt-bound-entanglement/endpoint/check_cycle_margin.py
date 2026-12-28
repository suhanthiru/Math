"""Exact permutation, derivative and example checks for cycle-margin.md."""
from fractions import Fraction as F
from itertools import permutations,combinations,product
from math import prod,factorial
def rising(a,n):
    return prod(a+i for i in range(n))
def falling(a,n):
    return prod(a-i for i in range(n))
def cycles(pi):
    seen=set()
    ans=[]
    for i in range(len(pi)):
        if i in seen:continue
        C=[]
        while i not in seen:
            C.append(i)
            seen.add(i)
            i=pi[i]
        ans.append(C)
    return ans
def poly(D,k,theta):
    return sum(falling(k,j)*falling(theta-1,k-j)*prod(D[i] for i in J)
               for j in range(min(len(D),k)+1) for J in combinations(range(len(D)),j))
def perm_check(m,rho):
    # Compare eigenvalues at all possible numbers of negative swaps.
    ps=list(map(cycles,permutations(range(m))))
    for k in range(1,5):
        theta=k/rho
        for j in range(m+1):
            D=[2]*j+[0]*(m-j)
            raw=sum(theta**len(cs)*prod(1-rho*prod(1-D[i] for i in C) for C in cs) for cs in ps)
            exact=raw*falling(theta-1,k)/rising(theta-k,m)
            assert exact==poly(D,k,theta)
            if k==1:assert exact==2*j+1/rho-1
    return 4*(m+1)
def derivative_check(rho,Z):
    # Directly multiply the monomial coefficients in s, using an
    # independently enumerated average over the three kinds of sites.
    z=[Z,Z/2,F(0),Z/5]
    h=[F(0),F(1,5),F(1),F(2,5)]
    tested=0
    for d in product((0,2),repeat=len(z)):
        p=[1]
        for a,b,di in zip(z,h,d):
            p=[(1+di*a)*x+di*b*y for x,y in zip(p+[0],[0]+p)]
        for k in range(1,6):
            th=k/rho
            derivative=factorial(k)*sum(v*falling(th-1,k-j)/factorial(k-j) for j,v in enumerate(p) if j<=k)
            total=0
            for states in product(range(3),repeat=len(z)):
                r=prod([a/Z*(1+Z*di),b,1-a/Z-b][l] for a,b,di,l in zip(z,h,d,states))
                dm=[di for di,l in zip(d,states) if l==1]
                total+=r*poly(dm,k,th)
            assert total==derivative
            tested+=1
    return tested
def color_check(rho,Z):
    c=1/rho-1
    tested=0
    for m in (1,2,3,5):
        z=Z/2
        y=z-F(1,6*m)
        for j in range(5):
            d=[2]*j+[0]*(4-j)
            total=0
            for states in product(range(m+2),repeat=4):
                r=prod(z/Z*(1+Z*di) if l==0 else 1-z/Z-m*(z-y) if l==m+1 else z-y for l,di in zip(states,d))
                total+=r*(m+c-sum(prod(1-di for l,di in zip(states,d) if l==i) for i in range(1,m+1)))
            assert total==(m+c)*(1+2*z)**j-m*(1+2*y)**j
            tested+=1
    return tested
if __name__=='__main__':
    assert __debug__
    T=F(543,1579)
    rho=(3*T-1)/(3-T)
    Z=T/(1-T)
    c=1/rho-1
    assert c==F(2072,25) and c*Z==F(1086,25)
    for t,m,bound in ((F(167,500),28,F(25,198)),(F(1667,5000),304,F(475,1209))):
        z=t/(1-t)
        assert (1-z/Z)//(z-F(1,2))==m
        assert m/(m+c)/2==bound
        print(t,m,bound)
    print('permutation checks',sum(perm_check(m,rho) for m in range(7)))
    print('heterogeneous derivative checks',derivative_check(rho,Z))
    print('color checks',color_check(rho,Z))
    print('passed')
