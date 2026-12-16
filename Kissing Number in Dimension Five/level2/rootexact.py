"""Integer replay for fixed-size rooted PSD moment tests.

The test uses ordinary monomials, direct Gram determinants, and k! times
the solid Legendre recurrence. Numerical search used shifted Chebyshev factors.
"""
import itertools as it
import time,sys,os,math
from pathlib import Path
from fractions import Fraction
import numpy as np

def check(b,c):
    if not b:raise ValueError(c)

def positive(A):
    A=[list(map(int,z)) for z in A]
    n=len(A)
    scale=max(A[i][i] for i in range(n))
    check(scale>0,'zero matrix')
    old=1;lo=Fraction(1)
    for i in range(n):
        h=A[i][i]
        if h<=0:raise ValueError(('nonpositive pivot',i,Fraction(h,old*scale)))
        lo=min(lo,Fraction(h,old*scale))
        for j in range(i+1,n):
            for k in range(j,n):
                p,r=divmod(h*A[j][k]-A[i][j]*A[i][k],old)
                if r:raise ArithmeticError('exact division')
                A[j][k]=p
        old=h
    return lo

def degrees(d):
    for l in range(d//3+1):
        r=d-3*l
        for h in ((1,2) if r%2 else (0,3)):
            row=(r-h.bit_count())//2
            if row<0:continue
            for parity in (1,-1):
                if parity<0 and row==0:continue
                yield l,h,row,parity

def polynomial(D,t,x,y,d,sgn):
    ts=[np.full(len(t),1,dtype=object)]
    xs=ts[:];ys=ts[:]
    for i in range(d):
        ts.append(t*ts[-1]);xs.append(x*xs[-1]);ys.append(y*ys[-1])
    f=[]
    for i in range(d+1):
        for j in range(d+1-i):
            for k in range(min(j,d-i-j)+1):
                if j==k:
                    if sgn==-1:continue
                    v=xs[j]*ys[k]
                else:v=xs[j]*ys[k]+sgn*ys[j]*xs[k]
                f.append((ts[i]*D**(d-i-j-k))*v)
    return np.array(f,dtype=object)
def legendre(k,r,p,q):
    if k==0:return 1
    a=1;b=r
    if k>=2:
        pq=p*q
        for i in range(2,k+1):a,b=b,(2*i-1)*r*b-(i-1)**2*pq*a
    return b

def evaluate(D,t,x,y,z,w,ip,l,h,deg,sign,weights,N,mode):
    # Off-diagonal projection is
    # det([[D,t,z],[t,D,w],[x,y,ip]]) in the scaled Gram matrix.
    v=weights
    if h&1:v=v*(D+t)
    if h&2:v=v*(D-2*t)
    def gram(x,y,z,w,j):
        return D*(D*j-y*w)-t*(t*j-x*w)+z*(t*y-D*x)
    if l:
        p=gram(x,y,x,y,D);q=gram(z,w,z,w,D)
        r=gram(x,y,z,w,ip)
        a=math.factorial(l)*p**l
        b=math.factorial(l)*q**l
        c=legendre(l,r,p,q)
    else:a=b=c=1
    F=polynomial(D,t,x,y,deg,sign)
    H=polynomial(D,t,z,w,deg,sign)
    T=(N-3)*c
    L=np.concatenate((F,H),axis=1)
    R=np.concatenate((F*(a*v)+H*(T*v),H*(b*v)+F*(T*v)),axis=1)
    if mode=='flint':
        from flint import fmpz_mat
        M=fmpz_mat(L.tolist())*fmpz_mat(R.T.tolist())
        return np.asarray([[int(x) for x in row] for row in M.tolist()],dtype=object)
    return L@R.T

def integral(X):
    check(X.dtype==np.float64,'dyadic input')
    d=max(float(x).as_integer_ratio()[1] for x in X.flat)
    return d,np.frompyfunc(int,1,1)(X*d)
def run(path,d=9,mode='python',chunk=3500):
    import hashlib
    s=time.monotonic()
    a=np.load(path,allow_pickle=False)
    print('archive',hashlib.sha256(Path(path).read_bytes()).hexdigest())
    X=a['x4']; weights=a['w'];N=int(a['N'])
    check(N>=4 and len(X)==len(weights) and X.shape[1]==6,'shape')
    D,X=integral(X);W,weights=integral(weights)
    print('rows',len(X),'N',N,'D',D,'W',W,flush=True)
    edges=list(it.combinations(range(4),2))
    def col(i,j):return edges.index(tuple(sorted((i,j))))
    desc=[]
    for t,(i,j) in enumerate(edges):
        a,b=[k for k in range(4) if k not in (i,j)]
        desc.append((t,col(i,a),col(j,a),col(i,b),col(j,b),col(a,b)))
    sites=np.vstack([X[:,q] for q in desc])
    weights=np.tile(weights,6)
    for k,h,r,p in degrees(d):
        A=0
        for i in range(0,len(sites),chunk):
            sl=slice(i,i+chunk)
            v=evaluate(D,*sites[sl].T,k,h,r,p,weights[sl],N,mode)
            A=A+v
        check((A==A.T).all(),'symmetry')
        low=positive(A)
        print('block',k,h,r,p,'size',len(A),'min relative pivot',float(low),'elapsed',round(time.monotonic()-s,1),flush=True)
    print('PASS rooted test of total degree through',d)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3] if len(sys.argv)>3 else 'python')
