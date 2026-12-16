"""Exact nonimplications at fixed cardinality five, even with all PSD kernels.
This is a statement about a method. It does not change the kissing number bounds.
"""
from itertools import combinations
from fractions import Fraction as Q
from math import comb, prod
from collections import Counter

def demand(t):
    if not t:raise ArithmeticError('fixed-5 counterexample failed')
def dot(x,y):return Q(sum(a*b for a,b in zip(x,y)),2)
def ground():
    X=[(1,1,0,0,0),(-1,0,1,0,0),
       (0,1,0,1,0),(0,1,0,0,1),(0,0,1,1,0),(0,0,1,0,1),
       (0,1,1,0,0),(0,0,0,1,1)]
    G=[[dot(a,b) for b in X] for a in X]
    demand(all(G[i][i]==1 for i in range(8)) and G[0][1]==Q(-1,2))
    demand(all(G[i][j] in [0,Q(1,2)] for i,j in combinations(range(8),2) if (i,j)!=(0,1)))
    return G

def weight(C,filler):
    if 0 not in C or 1 not in C:return filler
    if 7 in C:return 0
    if 6 in C and ({2,3}<=C or {4,5}<=C):return -2
    return 1

def minors(A):
    n=len(A); B=[r[:] for r in A]
    prev=1
    for i in range(n):
        d=B[i][i];yield d
        if d<=0:break
        for j in range(i+1,n):
            for k in range(i+1,n):
                B[j][k],r=divmod(B[j][k]*d-B[j][i]*B[i][k],prev)
                demand(r==0)
        prev=d

def witness(filler=100):
    G=ground()
    codes=[frozenset(c) for c in combinations(range(8),5)]
    z={c:weight(c,filler) for c in codes}
    mu=Counter()
    for C,a in z.items():
        S={i:sum(G[i][j] for j in C) for i in C}
        for i,j in combinations(C,2):
            mu[G[i][j]]+=a*(S[i]-S[j])**2
    marginal={}
    for k in range(5):
        for I in combinations(range(8),k):
            I=frozenset(I)
            marginal[I]=sum(v for c,v in z.items() if I<=c)
            demand(marginal[I]>=0)
    for I,v in marginal.items():
        if len(I)<4:
            demand(sum(marginal[I|{j}] for j in range(8) if j not in I)==(5-len(I))*v)
    pairs=[I for I in marginal if len(I)==2]
    H=[[marginal[I|J] for J in pairs] for I in pairs]
    hs=list(minors(H))
    demand(len(hs)==28 and min(hs)>0)
    print('28 leading minors positive, determinant',hs[-1])
    print('mass',sum(z.values()),'score coefficients',dict(mu))
    demand(mu[Q(-1,2)]==-3)
    return mu,Q(sum(z.values()))

def prove(mu,den,w1,w2):
    # Add constant-cross-angle five-point codes. Four base points have
    # inner product 1/2 with one another. The apex has dot t with all four.
    for t,B in [(Q(-3,4),w1),(Q(-3,8),w2)]:
        demand(4*t*t<Q(5,2))
        c=4*(3*t-Q(3,2))**2
        mu[t]+=B
        den+=B/c
    t=Q(-1,2)
    grid=(Q(-3,4),Q(-3,8),Q(0),Q(1,2))
    ell={x:prod((t-y)/(x-y) for y in grid if x!=y) for x in grid}
    for i in range(4):demand(sum(v*x**i for x,v in ell.items())==t**i)
    demand(all(mu[x]>0 for x in grid))
    rho=3*sum(v**2/mu[x] for x,v in ell.items())
    demand(rho<1)
    # This bound suffices for squares of cubics. For (1+t)(1-2t) times
    # a square of degree <=2, the differences of interpolation weights matter.
    # Check the second localizer independently by exact leading minors.
    def A(i):return sum(v*(1+x)*(1-2*x)*x**i for x,v in mu.items())
    L=[[A(i+j) for i in range(3)] for j in range(3)]
    scale=2**28
    demand(all((x*scale).denominator==1 for r in L for x in r))
    m=list(minors([[int(x*scale) for x in r] for r in L]))
    demand(len(m)==3 and min(m)>0)
    a=sum(v*(1-2*x)*x**4*(3+4*x)**2 for x,v in mu.items())
    b=sum(v*(1-2*x)*x**2*(2+8*x+7*x*x)**2 for x,v in mu.items())
    print(w1,w2,'mass',den,'rho',rho,'localizer minors',m,'old',a,'new',b)
    return a,b

if __name__=='__main__':
    mu,den=witness()
    for a,b in [(4,4),(4,5),(20,4)]:
        u,v=prove(mu.copy(),den,a,b)
        demand((u<0)==(b==4) and (v<0)==(a==4) and u*v!=0)
    print('PASS')
