"""Independent replay of the two S^2 upper bounds. Standard library only.

We obtain the polynomial by exact interpolation from integer function
evaluations, using closed forms for Legendre and the real parts of powers
for the circle kernel. Test the entire cube, including every permutation.
"""
from fractions import Fraction as F
from math import comb,lcm
from pathlib import Path
import json,sys,time
from functools import lru_cache
from itertools import product
HERE=Path(__file__).resolve().parent
def need(p,why):
    if not p:raise ValueError(why)

def pos(A,n):
    need(len(A)==n and all(len(x)==n for x in A) and all(type(y)==int for x in A for y in x),'matrix format')
    for i in range(n):
        for j in range(i):need(A[i][j]==A[j][i],'symmetry')
    M=[[F(x) for x in r] for r in A]
    for k in range(n):
        need(M[k][k]>0,'Schur pivot')
        for i,j in product(range(k+1,n),repeat=2):M[i][j]-=M[i][k]*M[k][j]/M[k][k]

def inverse(d):
    B=[[comb(d,j)*i**j*(d-i)**(d-j) for j in range(d+1)] for i in range(d+1)]
    rows=[list(map(F,r))+[F(i==j) for j in range(d+1)] for i,r in enumerate(B)]
    for i in range(d+1):
        rows[i]=[v/rows[i][i] for v in rows[i]]
        for j in range(d+1):
            if i==j:continue
            rows[j]=[a-rows[j][i]*b for a,b in zip(rows[j],rows[i])]
    R=[r[d+1:] for r in rows]
    a=lcm(*(x.denominator for r in R for x in r))
    return [[int(x*a) for x in r] for r in R]
def circle(k,c,norm):
    # Real part of (c+i sqrt(norm-c^2))^k
    return sum(comb(k,2*j)*c**(k-2*j)*(c*c-norm)**j for j in range(k//2+1))
def values(S,N,A,b,d):
    q=S.denominator
    L=q*d
    X=[i*(q+S.numerator)-L for i in range(d+1)]
    scale=(2*L)**d
    @lru_cache(None)
    def single(i):
        x=X[i]
        p=scale*sum(b)
        for k,v in enumerate(b,1):
            H=sum(comb(k,j)**2*(x-L)**(k-j)*(x+L)**j for j in range(k+1))
            p+=(N-1)*v*H*(2*L)**(d-k)
        return p
    @lru_cache(None)
    def f(i,j,k):
        M=A[k];u=2*i-d;v=2*j-d
        return sum(row[t]*circle(r,u,d*d)*circle(t,v,d*d)*d**(2*len(M)-2-r-t)
                   for r,row in enumerate(M) for t in range(len(row)))
    @lru_cache(None)
    def K(i,j,l):
        x,y,z=X[i],X[j],X[l]
        c=L*z-x*y
        h=(L*L-x*x)*(L*L-y*y)
        result=0
        for k in range(len(A)):
            D=L**(2*k)*d**(2*len(A[k])-2)
            need(scale%D==0,'normalization')
            result+=f(i,j,k)*circle(k,c,h)*(scale//D)
        return result
    H=[];D=[]
    for i,j,l in product(range(d+1),repeat=3):
        x,y,z=X[i],X[j],X[l]
        J=single(i)+single(j)+single(l)
        # The duplicate value of the third variable is +1, outside the grid.
        for r in [i,j,l]:
            for k in range(len(A)):
                den=L**(2*k)*d**(2*len(A[k])-2)
                J+=f(r,r,k)*(L*L-X[r]*X[r])**k*(scale//den)
        J+=(N-2)*(K(i,j,l)+K(j,l,i)+K(l,i,j))
        H.append(J);D.append(L**3+2*x*y*z-L*(x*x+y*y+z*z))
    return H,D

def apply(M,Q,k):
    n=len(M);a=n**(2-k)
    R=[0]*len(Q)
    for j in range(0,len(Q),n*a):
        for r in range(a):
            col=Q[j+r:j+r+n*a:a]
            for i,line in enumerate(M):
                R[j+r+i*a]=sum(x*y for x,y in zip(line,col) if x)
    return R

def check(d,A,B):
    V=inverse(d)
    for i in [2,1,0]:A=apply(V,A,i);B=apply(V,B,i)
    L=[[comb(i,j)*2**(d-i) for j in range(d+1)] for i in range(d+1)]
    R=[row[::-1] for row in L[::-1]]
    stack=[(A,B,0)];splits=0;depth=0
    while stack:
        U,H,k=stack.pop()
        depth=max(depth,k)
        if max(U)<0 or max(H)<0:continue
        # Strict on the domain using some nonnegative multiplier.
        if not any(a>=0 and b>=0 for a,b in zip(U,H)):
            lo=max([F(0)]+[F(a,-b) for a,b in zip(U,H) if b<0 and a>=0])
            top=[F(-a,b) for a,b in zip(U,H) if b>0]
            if not top or lo<min(top):continue
        splits+=1
        need(k<50 and splits<=30000,'unresolved')
        for M in (L,R):stack.append((apply(M,U,2-k%3),apply(M,H,2-k%3),k+1))
    return splits,depth

def replay(N,S):
    t=time.monotonic()
    f=HERE/'certificates'/('aux'+str(N)+'.json')
    data=json.loads(f.read_bytes())
    d=data['d']
    need((data['m'],data['N'],F(data['s']))==(3,N,S) and 1<=d<=12,'parameters')
    A=data['F'];b=data['a']
    need(len(A)==d+1 and len(b)<=2*d and all(type(v)==int and v>=0 for v in b),'weights')
    for k,r in enumerate(A):pos(r,d+1-k)
    H,D=values(S,N,A,b,2*d)
    n,d=check(2*d,H,D)
    print('PASS',N,S,'all permutations',n,'splits, depth',d,'seconds',round(time.monotonic()-t,1),flush=True)
if __name__=='__main__':
    replay(7,F(1,5));replay(8,F(251,1000))
