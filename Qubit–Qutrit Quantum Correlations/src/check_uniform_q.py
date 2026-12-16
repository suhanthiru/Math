"""All arithmetic below uses integers. Prove the two polynomial signs on
0 <= t <= 1 by replacing t with x/(x+1) and clearing the denominators.
No input artifacts or numerical optimizers are used.
"""
from itertools import permutations
from math import prod,factorial
idx=range(3)
def need(ok,message):
    if not ok:raise ArithmeticError(message)

def matrices(x,coef=1):
    a=x+1
    b=3*a*a+x*x
    d=[x-a,2*a,-x-a]
    y=[3*a*a-2*x*a-x*x,4*x*a,-3*a*a-2*x*a+x*x]
    s=[y[(i+1)%3]-y[(i+2)%3] for i in idx]
    l=[6*d[i]*a*a-a*d[i]**2-coef*x*y[i] for i in idx]
    # Actual h=y/b, ell=l/(3ab), lambda=(1+3t^2)/(3+t^2).
    lam=a*a+3*x*x
    L=[2*b*b+z*z+2*b*z for z in s]
    # P and R both scaled by N=3*a^2*b.
    N=3*a*a*b
    A=[[0,1,-1],[-1,0,1],[1,-1,0]]
    B=[[int(i!=j) for j in idx] for i in idx]
    P=[[3*a*a*y[i]*B[i][j] for j in idx] for i in idx]
    R=[[(A[i][j]*l[3-i-j]*d[j]-3*a*a*y[3-i-j]) if i!=j else 0 for j in idx] for i in idx]
    # Full symmetric block uses scale 2*N^2.
    A1=[m+[-r for r in m] for m in A]
    P1=[p+r for p,r in zip(P,R)]
    for sign in (1,-1):
        def entry(i,j):
            u,v=i%3,j%3
            z=0
            if i==j:z+=18*a**4*(L[u] if i<3 else 12*b*b-L[u])
            if max(i,j)>=3:
                z+=18*a**4*b*lam*B[u][v]*(sign if min(i,j)>=3 else 1)
            if sign<0 and min(i,j)>=3:
                z+=24*a**4*b*b*sum(r[u]*r[v] for r in A)
            return z+sum(2*N*(p[i]*a1[j]+a1[i]*p[j])-3*p[i]*p[j] for p,a1 in zip(P1,A1))
        J=[[entry(i,j) for j in range(6)] for i in range(6)]
        need(J==[list(r) for r in zip(*J)],'symmetry')
        need(all(sum(r[:3])==0 for r in J),'null vector')
        yield [r[1:] for r in J[1:]]
def minor(H,n):
    s=0
    for q in permutations(range(n)):
        m=sum(1 for i in range(n) for j in range(i) if q[j]>q[i])
        s+=(-1)**m*prod(H[i][v] for i,v in enumerate(q))
    return s
def coeff(values):
    # Consecutive increasing integer nodes. Newton interpolation in the
    # falling factorial basis. Determinants have integral coefficients.
    n=len(values)
    c=[0]*n
    d=[1]
    for j in range(n):
        t,u=divmod(values[0],factorial(j))
        need(u==0,'monomial integrality')
        for i,h in enumerate(d):c[i]+=t*h
        d=[v-j*w for v,w in zip([0]+d,d+[0])]
        values=[v-w for v,w in zip(values[1:],values)]
    return c
def run(coef=1):
    pts=[list(matrices(i,coef)) for i in range(41)]
    for k in (0,1):
        for j in range(1,6):
            r=coeff([minor(v[k],j) for v in pts[:8*j+1]])
            need(r[0]>0 and min(r)>=0,(k,j,r))
            n=max(i for i,x in enumerate(r) if x)
            print('real' if k==0 else 'imag','order',j,'degree',n,
                  'nonzero',sum(x!=0 for x in r),'least positive',min(x for x in r if x))
    print('PASS')
if __name__=='__main__':run()
