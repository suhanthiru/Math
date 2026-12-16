"""Energy perpendicular to one distinguished site. Integer-only evaluation."""
from energyexact import points,gcdscale,lift,score,report,simple,matrices,pivots
from itertools import permutations,combinations,product
from fractions import Fraction as F
from collections import defaultdict
from math import comb
import sys

def table(path):
    N,X,w=points(path)
    q=max(gcdscale(x.flat) for x in X[1:] if len(x))
    z=gcdscale(w)
    D=1<<q
    ws=[lift(x,z) for x in w]
    i=len(X[0])
    H=defaultdict(int)
    for k,T in enumerate(X[1:],2):
        if not len(T):continue
        edge=list(combinations(range(k),2))
        W=[[D]*k for _ in range(k)]
        pairs=[(x,y,[l for l in range(k) if l!=x and l!=y]) for x,y in permutations(range(k),2)]
        m=N-2
        for A in T:
            for (s,r),h in zip(edge,A):
                a=lift(h,q)
                W[s][r]=W[r][s]=a
            b=ws[i];i+=1
            for x,y,I in pairs:
                t=W[x][y]
                d=D*D-t*t
                c=sum(D*D-W[x][j]**2+2*(D*W[y][j]-t*W[x][j]) for j in I)
                u=0
                if k==4:
                    j,l=I
                    u=2*(D*W[j][l]-W[x][j]*W[x][l])
                if N:
                    g=2*d+m*c+m*(m-1)*u
                else:
                    g=(d,c,u)[k-2]
                H[t]+=b*g
    if i!=len(ws):raise ArithmeticError('weight indexing')
    return N,H,D,(24*sum(ws) if N else 2*(1<<z))*D*D

def scalar(H,D,A,d=12):
    V=[0]*(d+1)
    for t,z in H.items():
        for j in range(d+1):V[j]+=z;z*=t
    return [F(x,A*D**i) for i,x in enumerate(V)]
def inspect(path):
    N,H,D,Z=table(path)
    print(path,'N',N,'angles',len(H),'min',float(F(min(H.values()),Z)))
    if N:
        for sign,a,b in [(1,128,14),(1,127,16),(-1,-224,1),(-1,-210,2),(-1,-203,3),(-1,-199,4),(-1,-182,5)]:
            m=sum(v for u,v in H.items() if sign*256*u>=sign*a*D)
            g=F(b*sum(H.values())-(N-1)*m,Z)
            print('deficiency x projected energy',a,b,float(g))
    V=scalar(H,D,Z)
    print('ordinary, h0 and h1',float(V[0]),float(score(V,[0,0,3,4])),float(score(V,[0,2,8,7])))
    for i in range(13):
        out=[pivots(U) for U in matrices(V,i)]
        if any(any(x<=0 for x in p) for p in out):
            print('first degree with a nonpositive pivot',i,[[float(v) for v in p] for p in out])
            break
    for r in range(1,5):
        c=simple(V,r,L=9)
        if c:break
    return H,D,Z,V
if __name__=='__main__':
    for p in sys.argv[1:]:inspect(p)
