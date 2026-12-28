"""Finite checks for harmonic-paths.md. The sector tests use exact integers.
The floating Cholesky merely chooses a congruence. Every conclusion is checked
on a newly formed integer matrix. Run with NumPy, python-flint, assertions on.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
from collections import defaultdict
import numpy as np
from flint import fmpz_mat

# First bound for all internal exponents one. Second for all other patterns.
threshold={1:(6000,6000),2:(3233,2914),3:(1732,1344),4:(867,771),5:(443,382)}
K=F(49,24)

def mat(A):
    return fmpz_mat(np.asarray(A).tolist())
def congr(A):
    n=A.nrows()
    assert A==A.transpose() and n==A.ncols()
    # The congruence is invertible due to the certified positive diagonal.
    f=np.array(A.tolist(),dtype=float)
    Z=np.linalg.cholesky(f/f.diagonal().max())
    B=mat(np.rint(1.e8*np.linalg.inv(Z)).astype(np.int64))
    C=B*A*B.transpose()
    for i,row in enumerate(C.tolist()):
        assert 2*row[i]>sum(map(abs,row))

def groups(k):
    blocks=defaultdict(list)
    for v in product(range(3),repeat=k+2):
        d=tuple(v[1:].count(j)-int(v[0]==j) for j in range(3))
        blocks[d].append(v)
    assert sum(map(len,blocks.values()))==3**(k+2)
    for d,L in blocks.items():
        if d==tuple(sorted(d)):yield L
def omega(L,j):
    n=len(L)
    R=np.zeros((n,n),dtype=int);index={v:i for i,v in enumerate(L)}
    for i,v in enumerate(L):
        if v[0]==v[j]:
            for a in range(3):
                u=list(v);u[0]=u[j]=a
                R[index[tuple(u)],i]=1
    return mat(R)
def short(k):
    # Q=(2 Omega - I)/5, T=(3 I + 4 Omega)/15, T^-1=(15 I - 4 Omega)/3.
    count=0
    for L in groups(k):
        I=mat(np.eye(len(L),dtype=int))
        W=[omega(L,j) for j in range(1,k+2)]
        T=3*I+4*W[0]
        U=15*I-4*W[-1]
        for powers in product((1,2),repeat=k-1):
            if powers>powers[::-1]:continue
            r=threshold[k][int(2 in powers)]
            # Contract from leaf k+1 to leaf 1.
            M=I
            for j,p in enumerate(powers,1):
                M=M*(2*W[j]-I)**p
            A=(5*r*r*25**sum(powers))*U-10**8*(M.transpose()*T*M)
            if k==1:
                # Sharp case, semidefinite. Test by exact characteristic polynomial.
                cp=(-A).charpoly()
                assert all(x>=0 for x in cp.coeffs())
            else:congr(A)
            count+=1
    print('hops',k,'certified local bounds over 10000',threshold[k],
          'integer sector tests',count,flush=True)
def path_cost(n):
    B={}
    for k,(a,b) in threshold.items():
        B[k]=K*(F(a,10000)**n+(K**(k-1)-1)*F(b,10000)**n)
    return B
def types(k,n):
    # Restricted-growth strings label consecutive leaves with adjacent
    # repetitions forbidden. Minimize over all subdivisions into simple paths.
    B=path_cost(n)
    output=defaultdict(F)
    def rec(w):
        if len(w)==k+1:
            dp=[F(1)]
            for j in range(1,k+1):
                dp.append(min(dp[i]*B[j-i] for i in range(j)
                              if len(set(w[i:j+1]))==j-i+1))
            output[max(w)]+=dp[-1]
        else:
            for v in range(max(w)+2):
                if v!=w[-1]:rec(w+(v,))
    rec((0,))
    return output
def degree(n,k):
    coef=types(k,n)
    def cost(m):
        return sum(c*prod(range(m-1-j,m-1)) for j,c in coef.items())
    lo,hi=2,3
    while cost(hi)<1:hi=hi*2
    while lo+1<hi:
        mid=(lo+hi)//2
        if cost(mid)<1:lo=mid
        else:hi=mid
    assert cost(lo)<1<=cost(lo+1)
    return lo
def even(n):
    h=F(3,5)**n*(1+F(17,20)**n)/2
    return 2+int(F(24,25)/(h-F(1,5)**n))
def report():
    assert F(17,20)**2-F(4,21)*F(17,20)-F(5,9)>0
    assert F(443,10000)*F(93,50)**5<1
    assert F(3,5)**5*F(93,50)**4<1
    x=F(93,50)
    assert K*((x**5*F(443,10000))**94+(K**4-1)*(x**5*F(382,10000))**94)+10*K**5*(x**4*F(3,5)**5)**94<1
    for n in range(1,94):
        m=int((1 if n>=52 else F(3,5))*x**n)
        if m<=max(26,even(n)):continue
        assert sum(c*prod(range(m-1-j,m-1)) for j,c in types(5,n).items())<1
    print('verified degrees floor(c*(93/50)^N) for c=3/5 at every N and c=1 from 52')
    print('N even-sector bound, path bound (hops 1-5), combined degree')
    for n in (5,6,7,8,9,10,12,15,20,25,30,40,60,100):
        e=even(n);d=[degree(n,k) for k in range(1,6)]
        old=2+(24*5**(n-2))//(5**(n-2)-1)
        print(n,e,d,max(old,e,*d),flush=True)
if __name__=='__main__':
    assert __debug__
    for k in range(1,6):short(k)
    report()
    print('all checks passed')
