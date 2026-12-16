"""Recheck the entire-function certificate by direct binomial expansion.
Generate 900*2^12 times the claimed difference as integer exponential monomials.
"""
from collections import Counter
from itertools import product
from math import comb,factorial
def direct():
    # terms (multiplier, v-power, k-power, sinh-power, cosh-power)
    T=[(1,0,0,0,0),(1,1,0,0,0)]
    P=[(3,0,0,0,0),(3,1,0,0,0),(2,1,2,0,0)]
    Q=[(10,0,0,0,2),(10,1,0,0,2),(1,0,0,2,0),
       (10,1,0,0,4),(10,2,0,0,4),(7,1,0,2,2),(6,2,0,2,2)]
    N=[(comb(3,j),j,0,0,2*j) for j in range(4)]
    U=[(1,0,2,0,2),(-2,0,1,1,1),(1,0,0,2,0)]
    V=[(1,0,2,0,0),(2,1,1,1,1),(1,2,0,2,2)]
    L=Counter()
    for mode,A in [(100,product(T,P,P,N,U)),(-1,product(Q,Q,V))]:
        for factors in A:
            t=mode;i=s=0;j=4 if mode==-1 else 0;c=0 if mode==-1 else 4
            for n,x,y,w,z in factors:t*=n;i+=x;j+=y;s+=w;c+=z
            L[i,j,s,c]+=t
    M=Counter()
    for (i,j,s,c),t in L.items():
        for u in range(s+1):
            for v in range(c+1):
                M[i,j,s+c-2*(u+v)]+=(-1)**u*comb(s,u)*comb(c,v)*t*2**(12-s-c)
    return {k:v for k,v in M.items() if v}

def verify():
    m=direct()
    if not all(0<=i<=6 and -12<=w<=12 and 0<=j<=8 for i,j,w in m):raise ArithmeticError('support')
    if not all(m[i,j,-w]==(-1)**j*t for (i,j,w),t in m.items()):raise ArithmeticError('reflection')
    for i in range(7):
        def terms(n):
            for (r,j,w),y in m.items():
                if i==r and j<=n:
                    yield (w,j),y*w**(n-j)*factorial(j)*comb(n,j)
        for n in range(0,192,2):
            q=sum(y for _,y in terms(n))
            if (n<10 and q!=0) or (n>=10 and q<=0):raise ArithmeticError('sign')
        top=max(key for key,t in terms(192) if t)
        H,d=top
        row=dict(terms(192))
        if any(w*max(1,193-d)>H*(193-j) for (w,j),t in row.items() if w>0 and t<0):
            raise ArithmeticError('relative growth')
        budget=row[top]+sum(t for (w,j),t in row.items() if w>0 and t<0)
        if budget<=0:raise ArithmeticError('tail')
        scale=900*2**12
        q=sum(t for _,t in terms(10))
        if q%scale:raise ArithmeticError('integrality')
        print(i,'first',q//scale,'top',top,'at least',100*budget//row[top],'% left at 192')
    print('INDEPENDENT SERIES VERIFIED')
if __name__=='__main__':verify()
