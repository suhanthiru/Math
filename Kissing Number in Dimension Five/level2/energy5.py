"""Exact size-five counterexample for the total-energy cut.
Only Python's standard library is used. Points are described by an integer
Gram matrix with diagonal 8. A signed distribution is used only as a compact
way to describe nonnegative marginals through four sites.
"""
from math import comb
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
from fixed5 import minors

def check(p,why):
    if not p:raise ArithmeticError(why)
def gram(i,j):
    # x and -x, then z_i^+ and z_i^- for i=1,2,3 with
    # z_i^+/- = (e_5 +/- sqrt(7) e_{i+1})/sqrt(8).
    if i==j:return 8
    if i//2==j//2:return -8 if i<2 else -6
    return 0 if i<2 or j<2 else 1
def weight(U):
    if not {0,1}<=U:return 10
    return -1 if len({i//2 for i in U})==4 else 1
def pd(A):
    vals=list(minors(A))
    check(len(vals)==len(A) and min(vals)>0,('not positive definite',vals))
    return vals
def test():
    allpoints=range(8)
    sites=lambda k:[frozenset(C) for C in combinations(allpoints,k)]
    G=[[gram(i,j) for j in allpoints] for i in allpoints]
    z={I:weight(I) for I in sites(5)}
    mass=sum(z.values())
    check(mass==364,'mass')
    mu={I:sum(v for U,v in z.items() if I<=U) for k in range(5) for I in sites(k)}
    check(min(mu.values())>=0,'nonnegative marginal')
    for I,u in mu.items():
        if len(I)<4:
            check((5-len(I))*u==sum(mu[I|{i}] for i in allpoints if i not in I),'fixed size')
    E=sites(2)
    d=pd([[mu[e|f] for f in E] for e in E])
    print('nonnegative marginals',len(mu),'pair determinant',d[-1])
    # For every edge but the antipodal one, even arbitrary kernels on the
    # remaining points are PSD after conditioning. Polynomially scaled
    # perpendicular kernels vanish at the exceptional pair for order >0.
    H=Counter()
    for e in E:
        R=[i for i in allpoints if i not in e]
        A=[[mu[e|{i,j}] for j in R] for i in R]
        if e=={0,1}:
            check(all(G[0][i]==G[1][i]==0 for i in R),'equatorial condition')
            check(sum(map(sum,A))==36 and mu[e]==4,'constant local block')
        else:H[pd(A)[-1]]+=1
    print('conditional determinants at all other edges',sorted(H.items()))
    # Whole-set evaluation of the edge coefficients. B and G are scaled
    # by 64 and 8 respectively before normalizing by the total mass.
    B=Counter();M=Counter()
    for U,a in z.items():
        sums={i:sum(G[i][j] for j in U) for i in U}
        for i,j in combinations(U,2):
            B[G[i][j]]+=a*(sums[i]-sums[j])**2
            M[G[i][j]]+=a*sum(sums.values())
    check(dict(B)=={-8:0,-6:0,0:13872,1:59976},'B')
    check(dict(M)=={-8:-48,-6:16032,0:41952,1:66384},'G')
    print('B times 64',sorted(B.items()),'G times 8',sorted(M.items()))
    # Independent evaluation through nonnegative marginals.
    A=Counter()
    for I,u in mu.items():
        for i,j in combinations(I,2):
            R=tuple(I-{i,j})
            if len(R)==0:c=2*(8+G[i][j])
            elif len(R)==1:c=8+2*(G[i][R[0]]+G[j][R[0]])
            else:c=2*G[R[0]][R[1]]
            A[G[i][j]]+=u*c
    check(dict(M)==dict(A),'marginal evaluation')
    for t in (1,-2):
        # The basis is 1, 8t, (8t)^2. Drop positive common factors.
        J=[[sum((u//8)*(8+t*a)*a**(i+j) for a,u in M.items()) for j in range(3)] for i in range(3)]
        print('degree-five localizer',t,pd(J))
    h=lambda t:(t*(4*t+3)*(8*t-1))**2
    S=sum(u*h(Q(a,8)) for a,u in M.items())/(8*mass)
    check(S==Q(-243,182),'strict separation')
    print('PASS fixed-size five, all edge weights for B, G through degree five, degree-six G score',S)
if __name__=='__main__':test()
