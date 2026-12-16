"""Exact root-angle tests in elementary symmetric polynomials in the two legs.

For degree <= 3, compare the leading minors of each matrix to zero.
This verifier is independent of slices.py and of the numerical calibration.
For the ordinary and antipodal roots the transverse dimensions are 3 and 4.
"""
import hashlib, itertools, math, sys
from pathlib import Path
from collections import Counter, defaultdict
from fractions import Fraction as Q
import numpy as np

def expect(value,msg):
    if not value:raise ArithmeticError(msg)
def integers(a):
    b=[float(p).as_integer_ratio() for p in a.flat]
    D=max(d for i,d in b)
    return D,[i*(D//d) for i,d in b]
def minor(A):
    # Exact symmetric elimination, stopping on the first non-positive pivot.
    R=[r[:] for r in A]
    last=1
    for j in range(len(R)):
        p=R[j][j]
        if p<=0:return j
        for q in range(j+1,len(R)):
            for r in range(j+1,len(R)):
                v,b=divmod(p*R[q][r]-R[q][j]*R[j][r],last)
                expect(b==0,'division')
                R[q][r]=v
        last=p
    return len(A)
def features(u,v,task):
    return [(u+v)**a*(u*v)**b*(u-v)**e for a,b,e in task]
def poly(d,l,c,p,q):
    # Scalar multiples of normalized homogeneous Legendre or Gegenbauer.
    if l==0:return 1
    if l==1:return c
    if l==2:return d*c*c-p*q
    if l==3:return (d+2)*c**3-3*c*p*q
    raise ValueError(l)
def lifted(X,w,D,N,deg):
    E=list(itertools.combinations(range(4),2))
    shapes={}
    for anti in [False,True]:
        for j in range(deg+1):
            for e in [0,1]:
                terms=[(a,b,e) for b in range((deg-j-e)//2+1)
                       for a in range(1 if anti else deg-j-e-2*b+1)]
                if terms:shapes[anti,j,e]=terms
    Z={};count=Counter()
    for row,mass in zip(X,w,strict=True):
        G=[[D]*4 for _ in range(4)]
        for (i,h),u in zip(E,row,strict=True):
            expect(-D<=u and 2*u<=D,'inner product')
            G[i][h]=G[h][i]=u
        for i,h in E:
            z,r=[i0 for i0 in range(4) if i0 not in (i,h)]
            t=G[i][h]
            count[t]+=mass
            a,b,c,e=G[i][z],G[h][z],G[i][r],G[h][r]
            k=4 if t==-D else 3
            def inside(u,v,u1,v1,g):
                if k==4:
                    expect(u+v==0 and u1+v1==0,'antipodal')
                    return D*g-u*u1
                return (D*D-t*t)*g-D*(u*u1+v*v1)+t*(u*v1+v*u1)
            p=inside(a,b,a,b,D)
            q=inside(c,e,c,e,D)
            l=inside(a,b,c,e,G[z][r])
            expect(p>=0 and q>=0 and p*q>=l*l,'projected Gram matrix')
            for j in range(deg+1):
                P=mass*poly(k,j,p,p,p)
                R=mass*poly(k,j,q,q,q)
                T=mass*(N-3)*poly(k,j,l,p,q)
                for sign in range(2):
                    spec=shapes.get((k==4,j,sign))
                    if not spec:continue
                    key=(t,j,sign)
                    if key not in Z:Z[key]=[[0]*len(spec) for _ in spec]
                    M=Z[key]
                    f=features(a,b,spec);g=features(c,e,spec)
                    for A,u,v in zip(M,f,g):
                        r1=P*u+T*v;r2=R*v+T*u
                        for h0 in range(len(spec)):A[h0]+=r1*f[h0]+r2*g[h0]
    return count,Z

def run(path,deg,negative=False):
    expect(1<=deg<=3,'degree')
    print('sha256',hashlib.sha256(Path(path).read_bytes()).hexdigest(),flush=True)
    with np.load(path,allow_pickle=False) as f:
        X=f['x4'];w=f['w'];N=int(f['N'])
    expect(N==43 and X.shape==(len(w),6) and w.shape==(len(w),),'shape')
    D,A=integers(X);W,v=integers(w)
    expect(min(v)>0,'weights')
    rows=zip(*[iter(A)]*6,strict=True)
    counts,Z=lifted(rows,v,D,N,deg)
    expect(sum(counts.values())==6*sum(v),'total root weight')
    print('sites',len(v),'roots',len(counts),'degree',deg,'blocks',len(Z),
          'grid denominator',D,'weight denominator',W,flush=True)
    bad=[]
    for key,M in Z.items():
        if minor(M)<len(M):bad.append(key)
    print('failed',len(bad),'by order and parity',dict(Counter((j,e) for t,j,e in bad)))
    if bad:print('examples',[(str(Q(t,D)),j,e) for t,j,e in sorted(bad)[:8]])
    expect(bool(bad)==negative,'unexpected exact result')
    print('PASS',('negative control' if bad else 'all angular slices strictly positive definite'))
if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),'negative' in sys.argv[3:])
