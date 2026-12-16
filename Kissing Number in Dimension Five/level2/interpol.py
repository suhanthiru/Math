"""Independent integer interpolation and directed Bernstein verification on S^2 and S^3.

Sphere polynomials recovered from exact values on the equidistant
(2d+1)^3 grid. Upper controls propagate by integer midpoint operations
with upward rounding. Floating point is used only to guess multipliers.
"""
import numpy as np
from itertools import product
import json,sys,time,hashlib
from math import comb,lcm
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
from spherealt import inverse,apply,need,circle,pos,values
def sphere4(S,N,A,b,d):
    L=S.denominator*d
    X=[j*(S.numerator+S.denominator)-L for j in range(d+1)]
    scale=lcm(*range(1,len(b)+2))*(2*L)**d
    @lru_cache(None)
    def value(i):
        x=X[i]
        a=scale*sum(b)
        for k,v in enumerate(b,1):
            p=sum((-1)**h*comb(k-h,h)*(2*x)**(k-2*h)*L**(2*h) for h in range(k//2+1))
            a+=v*(N-1)*p*(scale//((k+1)*L**k))
        return a
    r=range(d+1)
    T=[[circle(k,2*i-d,d**2) for i in r] for k in range(len(A))]
    @lru_cache(None)
    def Fij(i,j,k):
        n=len(A[k])-1
        den=d**(2*n)*(2*L*L)**k
        need(scale%den==0,'division')
        return sum(c*T[u][i]*T[v][j]*d**(2*n-u-v) for u,row in enumerate(A[k])
                   for v,c in enumerate(row))*(scale//den)
    @lru_cache(None)
    def diag(i):
        return value(i)+sum(Fij(i,i,k)*(2*(L*L-X[i]**2))**k for k in range(len(A)))
    co=[[(-1)**h*comb(k,h)*comb(2*k-2*h,k) for h in range(k//2+1)] for k in range(len(A))]
    def pair(i,j,l):
        c=L*X[l]-X[i]*X[j]
        u=(L**2-X[i]**2)*(L**2-X[j]**2)
        return sum(Fij(i,j,k)*sum(v*c**(k-2*h)*u**h for h,v in enumerate(coeffs)) for k,coeffs in enumerate(co))
    @lru_cache(None)
    def at(i,j,l):
        x,y,z=X[i],X[j],X[l]
        p=diag(i)+diag(j)+diag(l)
        p+=(N-2)*(pair(i,j,l)+pair(j,l,i)+pair(l,i,j))
        return p,L**3+2*x*y*z-L*(x*x+y*y+z*z)
    G=[];D=[]
    for i,j,l in product(r,repeat=3):
        p,q=at(*sorted((i,j,l)))
        G.append(p);D.append(q)
    return G,D
def upper(a):
    b=max(abs(x) for x in a).bit_length()
    v=1<<max(0,b-37)
    return [-((-z)//v) for z in a]
def nonpos(G,D):
    g=G.max()
    if g<0:return 1
    if D.max()<0:return 2
    t=G>=0
    if D[t].max()>=0:return 0
    # Test an integer multiple p*D+q*G in int64 with q<=2^24.
    # Both control arrays are bounded in magnitude by 2^37.
    a=float((G[t]/(-D[t])).max())
    m=1<<24
    q=max(1,int(m/max(1.,a)))
    p=int(a*q)+1
    if p<=m+1 and (q*G+p*D).max()<0:return 3
    return 0
def verify(file,maximum=30000):
    start=time.monotonic()
    data=json.loads(Path(file).read_bytes())
    S=F(data['s']);m=data['m'];N=data['N'];k=data['d'];A=data['F'];b=data['a']
    need(type(m)==type(N)==type(k)==int and m in (3,4) and 3<=N<=30 and
         1<=k<=12 and 0<S<F(1,2),'sphere')
    d=2*k;n=d+1
    need(len(A)==k+1 and len(b)<=d and all(type(x)==int and x>=0 for x in b),'scalars')
    for j,h in enumerate(A):pos(h,k-j+1)
    print('S^'+str(m-1),'at',S,'exclude',N,'variable degree',d,hashlib.sha256(Path(file).read_bytes()).hexdigest(),flush=True)
    G,D=(sphere4 if m==4 else values)(S,N,A,b,d)
    V=inverse(d)
    for axis in (1,0,2):
        G=apply(V,G,axis);D=apply(V,D,axis)
    print('integer controls obtained',round(time.monotonic()-start,2),'s',flush=True)
    W=np.array([upper(G),upper(D)],np.int64).reshape(2,n,n,n)
    need(np.abs(W).max()<=1<<37,'scaling')
    H=np.array([[comb(i,j)<<(d-i) for j in range(n)] for i in range(n)],dtype=np.int64)
    Q=(H.T.copy(),H[::-1,::-1].T.copy())
    queue=[(W,0,(0,0,0))]
    counts=[0]*4;depth=0;last=0
    while queue:
        P,l,r=queue.pop()
        depth=max(depth,l)
        t=nonpos(*P);counts[t]+=1
        if t:continue
        if counts[0]-last>=1000:
            last=counts[0];print('progress',counts,'time',round(time.monotonic()-start,1),flush=True)
        need(l<69 and counts[0]<=maximum,'open box '+str((l,r)))
        # Integer rows of H sum to 2^d. The row products have
        # magnitude <= 2^(d+37), at most 2^61 before rounding.
        for i,h in enumerate(Q):
            W=-((-P@h)>>d)
            queue.append((W.transpose(0,3,1,2).copy(),l+1,(r[2]*2+i,*r[:2])))
    print('PASS all boxes',counts,'depth',depth,'seconds',round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':
    for file in sys.argv[1:]:verify(file)
