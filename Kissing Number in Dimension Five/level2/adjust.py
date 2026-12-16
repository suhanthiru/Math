"""An exact postprocessing step for the empty-set row.

Check directly that the change is feasible in the first two unions.
No assumption on the optimization procedure generating the tentative row.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json

def require(h,msg):
    if not h:raise ArithmeticError(msg)
def square(B,x):
    # Exact elimination gives x^T B^{-1} x, checking B at the same time.
    n=len(x)
    a=[list(map(Q,r)) for r in B];x=list(map(Q,x));z=Q(0)
    for k in range(n):
        p=a[k][k]
        require(p>0,'tail positivity')
        z+=x[k]*x[k]/p
        for i in range(k+1,n):
            r=a[i][k]/p
            x[i]-=r*x[k]
            for j in range(k+1,n):a[i][j]-=r*a[k][j]
    return z

def coefficients(p):
    # Bernstein expansion by homogenizing t=-u+v/2, u+v=1.
    n=len(p)-1
    R=[Q(0)]*(n+1)
    for i,a in enumerate(p):
        for j in range(i+1):
            t=a*comb(i,j)*(-1)**(i-j)/2**j
            for l in range(n-i+1):R[j+l]+=t*comb(n-i,l)
    return [v/comb(n,i) for i,v in enumerate(R)]
def certify(p):
    stack=[(coefficients(p),0)];depth=0;total=0;upper=-1
    while stack:
        B,k=stack.pop();depth=max(k,depth)
        if max(B)<0:
            upper=max(upper,max(B))
            continue
        require(k<50 and total<5000,('pair sign',k,total,min(B),max(B)))
        total+=1
        A=[];C=[]
        while B:
            A.append(B[0]);C.append(B[-1])
            B=[(u+v)/2 for u,v in zip(B,B[1:])]
        stack.extend(((A,k+1),(C[::-1],k+1)))
    print('Strict pair test. Subdivisions',total,'depth',depth,'upper',float(upper))
    return upper

def adjust(z,bits,M,P,H,file=None):
    from tomar import matrix
    A,g=matrix(z,'0_0')
    D=g<<bits
    require(len(A)==13 and A[0][0]==M*D,'basis order')
    old=[Q(v,D) for v in A[0][1:]]
    row=old if not file else [Q(x) for x in json.loads(Path(file).read_text())]
    require(len(row)==12,'new row')
    diff=[x-y for x,y in zip(row,old)]
    obj=D*square([r[1:] for r in A[1:]],row)
    # Round the optimum up to a short rational.
    obj=Q(int(obj*10**13)+1,10**13)
    require(all(sum(e)==0 for e,v in P[1].terms()),'singleton')
    r=Q(sum(int(v) for v in P[1].coeffs()),H)
    S=1-r-2*diff[0]
    require(S>0,'singleton adjustment')
    # Singleton residual is 1-scale*S, which must be strictly negative.
    scale=(1+Q(1,10**14))/S
    require(1-scale*S==-Q(1,10**14),'singleton margin')
    a=[Q(0)]*21
    for e,v in P[2].terms():
        require(not any(e[1:]) and e[0]<=20,'pair degree')
        a[e[0]]+=Q(int(v),H)
    for j,d in enumerate(diff[1:]):a[j]+=2*d
    certify(a)
    print('Empty-set adjustment',float(M),'to',float(obj),'scale',float(scale),
          'objective after scaling',float(obj*scale),flush=True)
    return obj,scale
