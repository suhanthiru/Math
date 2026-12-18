"""Independent check of the radial enlargement after tomar_alt.py all.
Apply the Euler operator in the power basis first. Multiply by t in
Chebyshev coordinates to compute the norm. No use of enlarge.py.
"""
import sys,zipfile
from math import comb
from fractions import Fraction as Q
from collections import defaultdict
import tomar_alt as T

def check(P,m,s,rho):
    if P.total_degree()>20:raise ValueError('degree')
    V=sum(((4*T.X[i]+1)*P.derivative(i) for i in range(m)),T.ZERO)-4*s*P
    M={tuple(map(int,h[:m])):int(v)*8**(20-sum(map(int,h))) for h,v in V.terms()}
    if len(M)!=len(V) or any(any(h[m:]) for h,v in V.terms()):
        raise ValueError('polynomial variables')
    # (8t)T_j = 3 T_{j+1} + 3 T_{|j-1|} - 2 T_j
    products=[{0:1}]
    for i in range(20):
        B=defaultdict(int)
        for j,k in products[-1].items():
            B[j+1]+=k*3
            B[abs(j-1)]+=k*3
            B[j]-=k*2
        products.append(B)
    for i in range(m-1,-1,-1):
        L=defaultdict(int)
        for h,v in M.items():
            for j,k in products[h[i]].items():
                L[h[:i]+(j,)+h[i+1:]]+=v*k
        M=L
    # More precise than the uniform T20 bound, but compute both.
    c=[1,rho]
    for i in range(2,21):c.append(2*rho*c[-1]-c[-2])
    L=[0]*21
    for h,v in M.items():L[sum(h)]+=abs(v)
    scale=4*8**20
    return Q(sum(L),scale),sum(x*y for x,y in zip(L,c))/scale
def main(path,d,s):
    delta=Q(d)
    s=int(s)
    if not(delta>0 and s>=0 and delta<Q(1,2)):raise ValueError('cutoff')
    a=1+delta*Q(4,3)
    with zipfile.ZipFile(T.ARCHIVE) as z:
        tags={x[6:-4] for x in z.namelist() if x.startswith('dense_') and x.endswith('.txt')}
        T.load_delta(path,tags)
        h,y,P,D=T.kernel(z,tags,include_pair=True)
    B=C=0
    for k in (2,3,4):
        x,v=check(P[k],k*(k-1)//2,s,a)
        B+=comb(44,k)*x
        C+=comb(44,k)*v
        T.out('row norm',k,float(x*h/D))
    # T_20(1+x) via its Taylor expansion. Derivatives at one follow
    # from the Chebyshev differential equation.
    E=U=Q(1)
    for j in range(20):
        E*=Q(400-j*j,(j+1)*(2*j+1))*(a-1)
        U+=E
    gap=44-h*(y+(a-1)*a**s*U*B/D)
    if not(gap>0 and U*B>=C>=B>0):
        raise ValueError('margin')
    T.out('weighted norm',h*B/D)
    T.out('PASS outer limit',Q(1,2)+delta,'power',s,'exact upper below',44-Q(int(gap*10**14)-1,10**14))
if __name__=='__main__':main(*sys.argv[1:])
