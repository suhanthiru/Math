"""An explicit strictly feasible augmented four-point dual for a scale control.

This checks an objective 232/5. It calibrates the sign and multiplicity
of the nonzero degree-nine term on the continuous domain. Its purpose
is to validate the method, not to improve the known upper bound.
Only the Python standard library is used.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from collections import Counter

# Coefficients in the normalized spherical harmonic basis, in dimension 5.
C=[Q(1)]+[Q(1001*n,10**9) for n in (4544988,9438828,13077793,10680064,
                                    5908158,0,0,0,1534862,152877)]
M=Q(232,5)
c=50001
a=1/(M*c*c)
eta=a/10**6
u=M*c
b=Q(9,10000)

def require(ok,why):
    if not ok:raise ArithmeticError(why)
def polynomials(d):
    # Coefficients in ascending powers. The recurrence is that of
    # C_k^(3/2)(t) divided by its value at t=1.
    g,h=[Q(1)],[Q(0),Q(1)]
    yield g
    for j in range(1,d+1):
        yield h
        g,h=h,[(Q(2*j+3)*x-j*y)/(j+3) for x,y in zip([0]+h,g+[0,0])]
def controls(p):
    n=len(p)-1
    # t=-1+3y/2, 0 <= y <= 1.
    m=[Q(3,2)**k*sum((-1)**(j-k)*comb(j,k)*p[j] for j in range(k,n+1)) for k in range(n+1)]
    return [sum(m[j]*comb(i,j)/comb(n,j) for j in range(i+1)) for i in range(n+1)]
def check_univariate():
    require(C[0]==1 and min(C)>=0 and len(C)==11,'zonal positivity')
    p=[Q(0)]*len(C)
    for q,F in zip(C,polynomials(10),strict=True):
        require(sum(F)==1,'zonal normalization')
        for i,f in enumerate(F):p[i]+=q*f
    require(sum(p)==sum(C),'endpoint')
    stack=[(controls(p),0)];count=0;depth=0
    while stack:
        B,k=stack.pop();depth=max(depth,k)
        if max(B)<-b:continue
        require(k<25,'insufficient univariate margin')
        L=[];R=[]
        while B:
            L.append(B[0]);R.append(B[-1])
            B=[(x+y)/2 for x,y in zip(B,B[1:])]
        stack.extend([(L,k+1),(R[::-1],k+1)]);count+=1
    print('Univariate controls passed. Bisections',count,'depth',depth,'strict margin',b,'mass',sum(C))
    return p
def kernel(I,J):
    # Return the sum of inner products of feature vectors divided by a.
    # Empty-set feature -u along the constant zonal coordinate, singleton
    # feature c*Phi(x), and pair feature Phi(x)+Phi(y).
    if not I and not J:return Counter({'1':u*u})
    if not I or not J:
        U=I or J
        return Counter({'1':-u*(c if len(U)==1 else 2)})
    scale=(c if len(I)==1 else 1)*(c if len(J)==1 else 1)
    h=Counter()
    for i,j in product(I,J):h['D' if i==j else tuple(sorted((i,j)))]+=scale
    return h
def union(k):
    X=range(k)
    sub=[A for j in range(3) for A in combinations(X,j)]
    v=Counter()
    for I,J in product(sub,repeat=2):
        if len(set(I+J))==k:v.update(kernel(I,J))
    return v
def check_unions():
    require(a>0 and eta>0 and u>0 and a*u*u==M,'empty-set kernel')
    require(union(0)=={'1':u*u},'objective term')
    # Collect the unions directly, then compare to the coefficients
    # obtained from (n+c-1)^2 times the sum of all ordered f-values.
    terms={1:(-2*u*c,c*c,0),2:(-4*u,4*c+2,2*(c+1)**2),
           3:(0,6,2*(2*c+3)),4:(0,0,4)}
    # On [-1,1/2] the factors of h are bounded by 3,1,25,
    # and the difference of two inner products is at most 3/2 in modulus.
    E=Q(3,2)**2*3*25
    for k in range(1,5):
        v=union(k)
        const,diag,off=terms[k]
        e=list(combinations(range(k),2))
        require(v==Counter({'1':const,'D':diag,**{r:off for r in e}}),'union coefficient')
        upper=a*(const+diag*sum(C)-b*len(e)*off)+int(k==1)
        if k>=3:upper+=eta*len(e)*(k-2)*E
        require(upper<=-Q(3,17778488896000)<0,'pointwise sign')
        print('union',k,'strict slack at least',-upper)
    print('PASS continuous augmented upper certificate',M,'positive multiplier',eta)
if __name__=='__main__':
    check_univariate()
    check_unions()
