"""Finite rounding checks and a direct audit on small bipartite tournaments."""
from fractions import Fraction as F
from itertools import product, combinations
from functools import cache
from collections import Counter

def positive_test():
    def T(n):return [0,F(10,9),F(8,9)][n%3]
    def cost(j):
        return F(4,9)*(j+F(1,4))**3-F(2*j*j+2*j,16)
    def upper(j,f):
        d=j+f
        return F(9,4)*(1-f)*d*d+F(3,4)*d**3-3*cost(j)
    for k in range(3):
        f=F(k,3)
        assert F(3,4)*f**3+F(9,4)*(1-f)*f**2+F(3,4)*max(0,1-2*f)*(3*f)**2<T(k)+6
        a=[upper(j,f) for j in range(1,8)]
        assert max(a)<T(k)+6
        # Cubic after shifting j = 4+l, as forward differences.
        b=a[3:]; coeff=[]
        while b:
            coeff.append(b[0])
            b=[y-x for x,y in zip(b,b[1:])]
        assert all(x<0 for x in coeff)
        print("residue",k,"j=1,2,3",*a[:3],"Newton coefficients from j=4",*coeff)
        for n in range(30):
            N=3*n+k
            s=[n+(i<k) for i in range(3)]
            E=s[0]*s[1]*s[2]+sum(a*(a-1)*b//2 for a,b in zip(s,s[1:]+s[:1]))
            assert 6*E==F(5,9)*N**3-N**2-3*N*f*(1-f)+T(k)
            for t in range(-n-2,n+2):
                assert (t-f)**2==t*(t-1)+(1-2*f)*(t-f)+f*(1-f)
    for m in range(5,40):
        c=F(m,3)
        for i in range(1,2*m+1):
            t=F(i,3)-c
            if 0<t<=c:assert 3*t*(2*t-c)<=c*(c+t)*t
    for n in range(1,30):
        for b in range(1,n+1):
            assert ((2*n+1-2*b)**2-1)<=4*(n+1)*n*(n-b)
    N=1500001
    assert F(3,N)+F(2,3*N*N)<F(2,10**6)
    assert 2*(F(15,1000)*N-3)>820
    for s in range(4):
        assert -F(s**3,20)+F(12,5)*s**2==F(4096,5)-F((s-32)**2*(s+16),20)
    for j in range(50):
        assert 3*cost(j)==F(4*j**3,3)+F(5*j*j,8)-F(j,8)+F(1,48)
    print("scalar tests passed")

def audit(a,b):
    I=range(a);J=range(a,a+b)
    # paths are triples on opposite sides. There is a unique directed
    # two-path for each choice of three vertices if such a path exists.
    def solve(t):
        paths=[];s=[0]*(a+b)
        for (i,j),k in zip(product(I,J),range(a*b)):
            s[i if t>>k&1 else j]+=1
        for i,k in combinations(I,2):
            for j,l in combinations(J,2):
                v=tuple(t>>(u*b+w-a)&1 for u,w in [(i,j),(i,l),(k,j),(k,l)])
                if v in ((0,1,1,0),(1,0,0,1)):
                    paths.append(frozenset(combinations((i,k,j,l),3)))
        @cache
        def hit(U):
            if not U:return 0
            return 1+min(hit(tuple(y for y in U if x not in y)) for x in U[0])
        w=hit(tuple(paths))
        for j in range(1,(a+b-1)//2+1):
            v=2*w+sum(max(0,j-r)*max(0,j+1-r) for r in s)
            assert 144*v>= (4*j+1)**3-18*j*(j+1)
            counts[j]=min(counts[j],v)
    counts={i:10**6 for i in range(1,(a+b-1)//2+1)}
    for t in range(1<<(a*b)):solve(t)
    print("tested",a,b,1<<(a*b),"minima",counts)
if __name__=='__main__':
    positive_test()
    for a,b in [(2,3),(3,3),(3,4),(3,5),(4,4)]:audit(a,b)
