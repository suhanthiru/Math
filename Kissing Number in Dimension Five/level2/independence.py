"""The two cuts are independent even with every PSD kernel on sets of size <= 2,
and every edge multiplier of degree <= 6. No fixed-size marginal equations here.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from collections import defaultdict

def require(t):
    if not t:raise ArithmeticError('failed exact independence check')

def square():
    # x,-x,y,-y for <x,y>=1/2
    G=[[(-1)**(i+j)*(Q(1) if i//2==j//2 else Q(1,2)) for j in range(4)] for i in range(4)]
    mass=(Q(1),Q(1,64),Q(1,4096),Q(0),Q(1,8192))
    sets=[frozenset(J) for k in range(3) for J in combinations(range(4),k)]
    S=[[8**(len(a)+len(b))*mass[len(a|b)] for b in sets] for a in sets]
    require(all(S[i][i]==1 and sum(abs(x) for x in S[i])<2 for i in range(len(S))))
    print('strict diagonal dominance off-diagonal sums',*sorted({sum(row)-1 for row in S}))
    mu=defaultdict(Q)
    for i,j in combinations(range(4),2):
        a,b=[G[i][k]-G[j][k] for k in range(4) if k not in (i,j)]
        mu[G[i][j]]+=mass[4]*2*a*b
    require(dict(mu)=={-1:-Q(4,8192),Q(1,2):-Q(1,8192),Q(-1,2):-Q(9,8192)})
    return mu
def L(t):
    grid=[Q(-3,4),Q(-3,8),Q(0),Q(1,2)]
    return {x:prod((t-y)/(x-y) for y in grid if x!=y) for x in grid}
def prove(extra):
    # Use 2048 units of the PSD functional, then genuine triangles. Normalize at the end.
    mu=defaultdict(Q,{x:2048*v for x,v in square().items()})
    total=Q(2048);N=total*Q(4,64)
    def tri(x,amount):
        nonlocal total,N
        c=Q(0) if x==Q(1,2) else Q(1,2)
        require(-1<=x<=Q(1,2) and (1-c)*(1+c-2*x*x)>0 and x!=c)
        coeff=amount/(2*(x-c)**2)
        require(coeff>0)
        total+=coeff;N+=3*coeff
        mu[x]+=coeff*2*(x-c)**2
    tri(Q(1,2),Q(1,4))
    tri(Q(-1,2),Q(9,4))
    ell=L(Q(-1))
    for k in range(4):require(sum(l*x**k for x,l in ell.items())==(-1)**k)
    for x,l in ell.items():tri(x,4*l*l)
    for x,z in extra.items():tri(x,Q(z))
    for x in ell:require(mu[x]==4*ell[x]**2+extra.get(x,0))
    require(mu[-1]==-1 and mu[Q(-1,2)]==0)
    old=sum(z*(1-2*x)*x**4*(3+4*x)**2 for x,z in mu.items())
    new=sum(z*(1-2*x)*x**2*(2+8*x+7*x*x)**2 for x,z in mu.items())
    print('extra',extra,'Lagrange',list(ell.values()),'scores',old,new,'normalizer',total,'N',N/total)
    return old,new
if __name__=='__main__':
    a,b=prove({})
    require(a==Q(-3,28) and b==Q(-1273,448))
    a,b=prove({Q(-3,8):2})
    require(a>0>b)
    a,b=prove({Q(-3,4):600})
    require(b>0>a)
    print('PASS strict separation in both directions')
