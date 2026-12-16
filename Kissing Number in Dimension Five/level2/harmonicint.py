"""Independent arbitrary-precision replay of full S^4 harmonic tests.
Uses a closed form for Z_k and integer matrix products. No Q119 library.
"""
from math import factorial as fact, comb
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import sys,time
import numpy as np
from rootexact import check,positive,integral,polynomial

def gegen(a,D,k):
    # 2^k D^k C_k^(3/2)(a/D). Its value at D is positive.
    v=0
    for r in range(1+k//2):
        q,s=divmod(fact(2*k-2*r+1),fact(k-r)*fact(r)*fact(k-2*r))
        check(s==0,'coefficient integrality')
        v+=(-1)**r*q*D**(2*r)*a**(k-2*r)
    return v

def inner(A,B,useflint):
    if not useflint:return A@B.T
    from flint import fmpz_mat
    P=fmpz_mat(A.tolist())*fmpz_mat(B.T.tolist())
    return np.array([list(map(int,row)) for row in P.tolist()],object)

def block(t,u,v,x,y,z,w,D,N,k,h,r,sign,useflint):
    # T, F, G are ordinary integer monomials scaled by D^r.
    T=np.stack([t**j*D**(r-j) for j in range(r+1)],axis=0)
    m=N-2;U=2**k*D**k*comb(k+2,2)
    assert gegen(D,D,k)==U
    b=w
    if h&1:b=b*(D+t)
    if h&2:b=b*(D-2*t)
    P=4*(U+sign*gegen(t,D,k))*b
    A=inner(T,T*P,useflint)
    if r==0 and sign<0:return A
    F=polynomial(D,t,u,v,r,sign)
    G=polynomial(D,t,x,y,r,sign)
    J=gegen(u,D,k)+sign*gegen(v,D,k)
    L=gegen(x,D,k)+sign*gegen(y,D,k)
    C=inner(T,(F*J+G*L)*(m*b),useflint)
    Q=(m-1)*gegen(z,D,k)
    B=inner(np.hstack([F,G]),np.hstack([(F*U+G*Q)*(m*b),(G*U+F*Q)*(m*b)]),useflint)
    return np.block([[A,C],[C.T,B]])

def indices():
    # Edges in a different order from both search and fixed-point code.
    E=list(combinations(range(4),2))
    def at(i,j):return E.index(tuple(sorted((i,j))))
    for j,i in reversed(E):
        b,a=[k for k in range(4) if k!=i and k!=j]
        yield [at(i,j),at(i,a),at(j,a),at(i,b),at(j,b),at(a,b)]

def specs(d):
    for j in range(1,d+1):
        t=d-j
        for h in ((1,2) if t%2 else (0,3)):
            r=(t-h.bit_count())//2
            if r<0:continue
            for s in (1,-1):yield j,h,r,s

def run(path,d=9,impl='flint',minorder=1,maxorder=12,chunk=2600):
    st=time.monotonic()
    print('file',path,'archive',sha256(Path(path).read_bytes()).hexdigest())
    inp=np.load(path,allow_pickle=False)
    N=inp['N'].item()
    D,X=integral(inp['x4']);W,w=integral(inp['w'])
    check(N>=5 and X.shape==(len(w),6) and min(w)>=0,'input')
    Y=np.vstack([X[:,a] for a in indices()])
    w=np.tile(w,6)
    count=0
    for k,h,r,s in specs(int(d)):
        if k<int(minorder) or k>int(maxorder):continue
        H=0
        for j in range(0,len(w),chunk):
            sl=slice(j,j+chunk)
            H=H+block(*Y[sl].T,w[sl],D,N,k,h,r,s,impl=='flint')
        check(np.array_equal(H,H.T),'symmetry')
        pivot=positive(H)
        count+=1
        print('block',k,h,r,s,'dimension',len(H),'min relative pivot',float(pivot),
              'elapsed',round(time.monotonic()-st,1),flush=True)
    print('PASS harmonic integer blocks',count,'through total degree',d)
def test():
    from audit_aux import reference
    from auxiliary import describe
    from fractions import Fraction as Q
    X=np.array([(-7.,3.,-1.,5.,4.,-2.),(-32.,8.,-6.,-8.,6.,4.)])/32
    w=np.array([13./128,91./32])
    N=43;m=N-2
    profile,fs,n=describe(0,9)
    V=reference(X,w,N,profile,fs,n)
    D,X=integral(X);W,w=integral(w)
    Y=np.vstack([X[:,a] for a in indices()])
    w=np.tile(w,6)
    seen=0
    for k,h,r,s in specs(9):
        B=block(*Y.T,w,D,N,k,h,r,s,True)
        U=2**k*D**k*comb(k+2,2)
        scale=D**(h.bit_count()+2*r)*W*U*m*(m-1)
        for z in B[np.triu_indices(len(B))]:
            check(V[seen]==Q(z,scale),('reference',k,h,r,s,seen))
            seen+=1
    check(seen==len(V),'coverage')
    print('PASS full harmonic FLINT against direct rational evaluation',seen)

if __name__=='__main__':
    if sys.argv[1]=='test':test()
    else:run(*sys.argv[1:])
