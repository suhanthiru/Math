"""Exact tests in the projected near-contact sets of a four-point table.

Use monomials, signed factorial-scaled solid harmonics and integers.
Only the deficit multiplier uses a bound on the number of neighbours.
The three required local bounds are verified separately by the aux files.
"""
from itertools import combinations,permutations
from fractions import Fraction as F
from collections import Counter
from math import factorial
from pathlib import Path
import numpy as np
import sys,time,hashlib

def check(x,r):
    if not x:raise ArithmeticError(r)
def exact(a):
    p=[float(k).as_integer_ratio() for k in a.flat]
    g=max(v for u,v in p)
    return [u*(g//v) for u,v in p],g
def inertia(A):
    # Exact PSD test. Strictly positive pivots whenever possible.
    n=len(A)
    check(all(A[i][j]==A[j][i] for i in range(n) for j in range(i)),'asymmetric')
    M=[list(map(F,r)) for r in A]
    nz=0
    for i in range(n):
        r=M[i][i]
        if r<0:return False,i,nz
        if not r:
            if any(M[i][i+1:]):return False,i,nz
            nz+=1;continue
        for h in range(i+1,n):
            q=M[h][i]/r
            for j in range(i+1,n):M[h][j]-=q*M[i][j]
    return True,n,nz

SPECS={'near':(999,2000,14),'wide':(12,25,15),'far':(23,50,16)}
def matrices(path,spec,degree):
    p0,q0,M=SPECS[spec]
    Z=np.load(path,allow_pickle=False)
    N=int(Z['N']);m=N-2
    x,D=exact(Z['x4']);w,den=exact(Z['w'])
    check(len(x)==6*len(w) and min(w)>0 and N==43,'input')
    E=list(combinations(range(4),2))
    def e(i,j):return E.index(tuple(sorted((i,j))))
    perms=[(e(i,j),e(i,k),e(i,l),e(j,k),e(j,l),e(k,l)) for i,j,k,l in permutations(range(4))]
    def hit(a):return int(q0*a>=p0*D)
    # Group contributions with the same upper-triangular projection data.
    diag=Counter();trip=Counter();quad=Counter()
    for h,mass in enumerate(w):
        row=x[6*h:6*h+6]
        signs=[hit(v) for v in row]
        for i,j,k,l,r,s in perms:
            if not signs[i]:continue
            diag[row[i],signs[j]]+=mass
            if not signs[j]:continue
            a,u,v,b,c,t=row[i],row[j],row[k],row[l],row[r],row[s]
            trip[a,u,b,signs[k]]+=mass
            if signs[k]:quad[a,u,v,b,c,t]+=mass
    # Q4[j] is the sum over a projected neighbour set on the 3-sphere.
    # R4 multiplies each sum by its local count deficit.
    Q4=[0]*(degree+1);R4=[0]*(degree+1)
    for (a,h),mass in diag.items():
        for j in range(degree+1):
            v=mass*(j+1)*(D*D-a*a)**j
            Q4[j]+=v
            R4[j]+=(M-1-m*h)*v
    # For the second projection, retain a constant coordinate at j=0.
    # A separate indicator records whether the remaining leg is near.
    H=[[[0]*(degree-j+2+(j==0)) for _ in range(degree-j+2+(j==0))] for j in range(degree+1)]
    H[0][0][0]=sum(diag.values())
    def norm(a,u,b):return D*(D*D-a*a-u*u-b*b)+2*a*u*b
    def features(b):return [b**i for i in range(degree+1)]
    for (a,u,b,h),mass in trip.items():
        e=(D*b-a*u);q=(D*D-a*a)*(D*D-u*u)
        prev,U=0,1
        B=features(b);p=norm(a,u,b)
        check(p>=0,'length')
        for j in range(degree+1):
            v=m*mass*U
            Q4[j]+=v
            R4[j]+=(M-2-(m-1)*h)*v
            prev,U=U,2*e*U-q*prev
            W=B[:degree-j+1]+[hit(b)]
            G=H[j];off=int(j==0)
            if off:
                for k,a0 in enumerate(W,1):
                    G[0][k]+=mass*m*a0;G[k][0]+=mass*m*a0
            factor=mass*m*factorial(j)*p**j
            for i,x0 in enumerate(W,off):
                f=x0*factor
                for l,y0 in enumerate(W,off):G[i][l]+=f*y0
    for (a,u,v,b,c,t),mass in quad.items():
        e=(D*D-a*a)*t-D*(u*v+b*c)+a*(u*c+v*b)
        q=norm(a,u,b)*norm(a,v,c)
        check(e*e<=q,'projected pair')
        prev,U=0,1
        B=features(b);C=features(c)
        for j in range(degree+1):
            V=mass*m*(m-1)*U
            prev,U=U,(2*j+1)*e*U-j*j*q*prev
            G=H[j];off=int(j==0)
            Y=C[:degree-j+1]+[hit(c)]
            for i,x0 in enumerate(B[:degree-j+1]+[hit(b)],off):
                f=x0*V
                for l,y0 in enumerate(Y,off):G[i][l]+=f*y0
    tot=sum(w)*24
    print('rows',len(w),'sites in sums',len(diag),len(trip),len(quad),'denominator',D,flush=True)
    def ratio(c,j):return F(c*(N-1),tot*(j+1)*D**(2*j))
    return [ratio(c,j) for j,c in enumerate(Q4)],[ratio(c,j) for j,c in enumerate(R4)],H

def verify(path,degree=6,levels='near',mode='report'):
    start=time.monotonic()
    print('sha',hashlib.sha256(Path(path).read_bytes()).hexdigest(),flush=True)
    bad=0
    for spec in levels.split(','):
        q,r,H=matrices(path,spec,degree)
        print('threshold',spec,SPECS[spec],flush=True)
        for label,values in [('single',q),('deficit',r)]:
            print(label,[(j,str(v)) for j,v in enumerate(values) if v<0],flush=True)
            bad+=sum(t<0 for t in values)
        rr=[inertia(A) for A in H]
        bad+=sum(not c for c,k,p in rr)
        print('double',[(i,k,p) for i,(c,k,p) in enumerate(rr) if not c],flush=True)
    print('negative tests',bad,'elapsed',round(time.monotonic()-start,2),flush=True)
    if mode=='reject':check(bad>0,'no violation')
    elif mode=='prove':check(bad==0,'violations')
    else:check(mode=='report','mode')
    if mode!='report':print('PASS',mode)
if __name__=='__main__':
    p,d,*args=sys.argv[1:]
    verify(p,int(d),*args)
