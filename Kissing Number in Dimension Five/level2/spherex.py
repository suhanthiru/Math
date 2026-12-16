"""Integer certificate checker for auxiliary fixed-size three-point bounds.

No solver or floating-point polynomial evaluations are used in check().
Uses python-flint integer matrices for Bernstein subdivision.
"""
from pathlib import Path
from itertools import permutations,product
from math import lcm,comb
from fractions import Fraction as Q
from flint import fmpz_mat
import math,sys,json,time,hashlib
ROOT=Path(__file__).resolve().parent

def check(b,msg='failed'):
    if not b:raise ArithmeticError(msg)

def extract(name,dest,bits=32):
    from localbv import Three
    import numpy as np
    f=np.load(ROOT/'scratch'/(name+'.npz'))
    s=Q(str(float(f['S'])))
    d=int(f['d']);m=int(f['m']);N=int(f['N']);t=int(f['top'])
    K=Three(d,t,float(s),N,m)
    w=f['theta']
    def block(b):
        H=np.rint(b.mat(w)*(1<<bits)).astype(np.int64)
        H+=np.eye(b.dim,dtype=np.int64)*(b.dim+1)
        return H.tolist()
    r=dict(m=m,N=N,s=str(s),d=d,F=[block(b) for b in K.blocks],
           a=[max(0,int(round(v*(1<<bits)))) for v in w[K.cone.k:]])
    Path(dest).write_text(json.dumps(r,indent=1)+'\n',encoding='utf8')

def add(P,H,c=1):
    out=P.copy()
    for m,v in H.items():
        out[m]=out.get(m,0)+c*v
        if not out[m]:del out[m]
    return out
def mul(P,H):
    out={}
    for (i,j,k),u in P.items():
        for (r,s,l),v in H.items():
            m=(i+r,j+s,k+l)
            out[m]=out.get(m,0)+u*v
    return {m:v for m,v in out.items() if v}
def times(P,c):
    return {m:c*z for m,z in P.items() if z*c}
one={(0,0,0):1}
x={(1,0,0):1};y={(0,1,0):1};z={(0,0,1):1}
def radial(n,h,w,R):
    P=[one,w]
    for k in range(1,h):
        M=add(times(mul(P[-1],w),2*k+n-2),mul(P[-2],R),-k)
        P.append(times(M,Q(1,k+n-2)))
    return P[:h+1]
def orthogonal(t,S,d):
    u=times(add(times(t,2),one,1-S),1/(1+S))
    return radial(2,d,u,one)

def build(S,N,m,F,a):
    d=len(F)-1
    X=orthogonal(x,S,d);Y=orthogonal(y,S,d)
    R=mul(add(one,mul(x,x),-1),add(one,mul(y,y),-1))
    B=radial(m-1,d,add(z,mul(x,y),-1),R)
    A=times(one,sum(a))
    for H,c in zip(radial(m,len(a),x,one)[1:],a):
        A=add(A,H,c*(N-1))
    G={}
    for k,M in enumerate(F):
        W={}
        for i,row in enumerate(M):
            for j,c in enumerate(row):
                W=add(W,mul(X[i],Y[j]),c)
        G=add(G,mul(W,B[k]))
    for (i,j,l),v in G.items():
        A=add(A,{(i+j,0,0):v})
    A=add(A,G,N-2)
    # Sum over six orderings. A positive scale factor is immaterial.
    P={}
    for h,c in A.items():
        for e in permutations(h):P[e]=P.get(e,0)+c
    return {e:v for e,v in P.items() if v}
def validate(path):
    Y=json.loads(Path(path).read_bytes())
    N,m,d=(Y[k] for k in ('N','m','d'))
    S=Q(Y['s']);F=Y['F'];a=Y['a']
    check(all(type(v)==int for v in [N,m,d]) and 3<=N and 3<=m and -1<S<1 and d>=0,'parameters')
    check(len(F)==d+1 and all(type(v)==int and v>=0 for v in a),'scalar signs')
    for k,W in enumerate(F):
        h=d-k+1
        check(len(W)==h and all(len(t)==h for t in W) and all(type(x)==int for t in W for x in t),'block format')
        check(W==[list(v) for v in zip(*W)],'block symmetry')
        for j in range(1,h+1):
            check(fmpz_mat([t[:j] for t in W[:j]]).det()>0,'nonpositive minor')
    return S,N,m,F,a
def transform(n,S):
    # x = -(1-u) + S u, homogenize to degree n with (1-u)+u.
    c=S.numerator;b=S.denominator
    R=[]
    D=lcm(*(comb(n,i) for i in range(n+1)))
    for i in range(n+1):
        v=[]
        for k in range(n+1):
            w=sum(comb(k,j)*comb(n-k,i-j)*(-b)**(k-j)*c**j for j in range(k+1) if 0<=i-j<=n-k)
            v.append(w*b**(n-k)*(D//comb(n,i)))
        R.append(v)
    return fmpz_mat(R)
def forward(L,M,n):
    # Apply a 1-D map to the first index, cycling the result.
    A=(L*M).entries()
    return fmpz_mat(n,n*n,[A[i*n*n+j] for j in range(n*n) for i in range(n)])
def first(P,d,T):
    n=d+1
    D=lcm(*(c.denominator for c in P.values()))
    L=fmpz_mat(n,n*n,[int(P.get(idx,0)*D) for idx in product(range(n),repeat=3)])
    for i in range(3):L=forward(T,L,n)
    return L
def done(G,D):
    H=G.entries()
    if max(H)<0:return 1
    S=D.entries()
    if max(S)<0:return 2
    # Find a common nonnegative lambda with G+lambda D negative.
    p,q=0,1
    for a,b in zip(H,S):
        if a>=0:
            if b>=0:return 0
            if a*q>p*(-b):p,q=a,-b
    for a,b in zip(H,S):
        if b>0 and a*q+b*p>=0:return 0
    # Can increase p/q slightly, retaining strictly negative coefficients.
    return 3
def verify(path,limit=15000):
    start=time.monotonic()
    S,N,m,F,a=validate(path)
    print('sha256',hashlib.sha256(Path(path).read_bytes()).hexdigest())
    print('PD, nonnegative signs checked. Excluding',N,'in dimension',m,'at',S,flush=True)
    Qp=build(S,N,m,F,a)
    d=max(2,max(map(max,Qp)));n=d+1
    print('polynomial recovered terms',len(Qp),'variable degree',d,flush=True)
    T=transform(d,S)
    H=first(Qp,d,T)
    det={(0,0,0):1,(1,1,1):2,(2,0,0):-1,(0,2,0):-1,(0,0,2):-1}
    D=first(det,d,T)
    L=[[comb(i,j)<<(d-i) for j in range(n)] for i in range(n)]
    half=[fmpz_mat(L),fmpz_mat([row[::-1] for row in L[::-1]])]
    counts=[0]*5;depth=0
    queue=[(H,D,0,[0,0,0])]
    while queue:
        G,C,k,r=queue.pop()
        depth=max(depth,k)
        if not k%3 and (r[0]<r[1] or r[1]<r[2]):
            # Symmetric cube. A sorted point lies in a box with sorted indices
            # by assigning all boundary ties the same way.
            counts[4]+=1;continue
        why=done(G,C);counts[why]+=1
        if why:continue
        if counts[0]%1000==0:print('progress',counts,round(time.monotonic()-start,2),flush=True)
        check(k<65 and counts[0]<=limit,'unresolved box at '+str((k,r)))
        for h,L in enumerate(half):
            u=r.copy();u[k%3]=u[k%3]*2+h
            queue.append((forward(L,G,n),forward(L,C,n),k+1,u))
    print('PASS strict on continuous domain',counts,'depth',depth,'seconds',round(time.monotonic()-start,3))
    return S,N,m
if __name__=='__main__':
    if sys.argv[1]=='extract':
        extract(*sys.argv[2:4],*map(int,sys.argv[4:]))
        verify(sys.argv[3])
    else:
        for file in sys.argv[1:]:verify(file)
