"""Independent exact replay of Nyam-Osor's k=6 degree-12 certificate.

Python 3.10+ and NumPy. Read data, never execute third-party code. No SDP
solver. The only floating point operations are formatting final diagnostics.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
import hashlib
from itertools import combinations_with_replacement, permutations, product
import json
from math import comb, lcm
from pathlib import Path
import zipfile

import numpy as np

D = 12
ROUND = 10**22
Q_SCALE = lcm(*range(1, D+2))  # clears denominators of all P_j^(4)

GRID = 1 << 32
NPAIR = 6
N = [2*NPAIR, 43-2*NPAIR]
TYPES = range(2)
T = "PU"


def require(condition, label):
    if not condition:
        raise ValueError(label)


def load():
    path = Path(__file__).with_name("paircap_supplement.zip")
    require(hashlib.sha256(path.read_bytes()).hexdigest() ==
            "25d55f9047661cb08018a96a76999ddcc83a1db5d34e999ee20c4a99c1a12222", "archive hash")
    with zipfile.ZipFile(path) as z:
        raw = z.read("certificate/k6d12_a.json")
    require(hashlib.sha256(raw).hexdigest() ==
            "67af11d407c37d4b313a54a0c0342791b4ea62aee8db3d76304667597416d6d0", "certificate hash")
    a = json.loads(raw)
    require((a['k'],a['m'],a['d']) == (6,31,D), "problem")
    return a


def matrix(raw, n, pd):
    A = [[Q(c) for c in row] for row in raw]
    require(len(A)==n and all(len(row)==n for row in A), "shape")
    require(all(A[i][j]==A[j][i] for i,j in product(range(n),repeat=2)), "symmetry")
    if pd:
        # B = floor(ROUND*A)-nI suffices: ROUND*A-B is diagonally dominant PSD.
        B = [[int(x*ROUND//1)-n*(i==j) for j,x in enumerate(row)] for i,row in enumerate(A)]
        old = 1
        for k in range(n):
            piv = B[k][k]
            require(piv>0, "nonpositive leading minor")
            for i in range(k+1,n):
                for j in range(k+1,n):
                    q,r = divmod(piv*B[i][j] - B[i][k]*B[k][j],old)
                    require(r==0, "Bareiss division")
                    B[i][j]=q
            old=piv
    return A


def zonal(n):
    # Z_j(t) = sum_r c_r t^(j-2r). The lifted polynomial
    # sum c_r (x.y)^(j-2r) (||x||² ||y||²)^r is harmonic in each variable.
    # Obtain c from this Laplacian equation, check against the Gegenbauer recurrence.
    z = []
    for j in range(D+1):
        row = [Q(1)]
        for r in range(1,j//2+1):
            m = j-2*r
            row.append(-row[-1]*(m+2)*(m+1)/(2*r*(n+2*j-2*r-2)))
        row = [x/sum(row) for x in row]
        if j>0:
            for r,x in enumerate(row):
                a = z[j-1][r] if r<len(z[j-1]) else 0
                b = z[j-2][r-1] if r>0 else 0
                require((j+n-3)*x == (2*j+n-4)*a - (j-1)*b, "zonal recurrence")
        require(sum(row)==1, "normalization")
        z.append(row)
    return z


def basis4(row,j):
    # Q_j(u,v,t) = sum_r c_r (t-uv)^(j-2r) (1-u²)^r (1-v²)^r
    terms = defaultdict(int)
    for r,x in enumerate(row):
        m = j-2*r
        require((x*Q_SCALE).denominator==1, "Q denominator")
        for s,a,b in product(range(m+1),range(r+1),range(r+1)):
            terms[s+2*a,s+2*b,m-s] += int(x*Q_SCALE)*(-1)**(s+a+b)*comb(m,s)*comb(r,a)*comb(r,b)
    return {e:c for e,c in terms.items() if c}


def read_blocks(a):
    F = {(i,j):matrix(a['F'][T[i]+str(j)],2*(D-j+1),True) for i in TYPES for j in range(D+1)}
    E = {j:matrix(a['E'][str(j)],2,True) for j in range(2,D+1,2)}
    c = {j:Q(a['c'][str(j)]) for j in range(1,D+1,2)}
    require(all(x>=0 for x in c.values()), "negative odd coefficient")
    G = {i:matrix(a['G'][T[i]],2,False) for i in TYPES}
    F0 = matrix(a['F0'],2,False)
    print("32 positive definite matrices, 6 nonnegative scalars, 3 symmetric free matrices")
    return F,E,c,G,F0


def exact_count(blocks,k):
    # Direct evaluation at all equal and at pairs (p,-p).
    # Q_j vanishes for j>0 because projected vectors have zero lengths.
    F,E,c,G,F0 = blocks
    n = [2*k,43-2*k]
    def constant(A):
        return sum(n[b]*n[h]*A[b][h] for b,h in product(TYPES,repeat=2))
    def f(a):
        return F0[a][a]+sum(A[a][a] for A in E.values())+a*sum(c.values())
    @cache
    def K(a,u,v):
        start=a*(D+1)
        return G[a][a][a]+sum(F[a,0][start+i][start+j]*u**i*v**j for i,j in product(range(D+1),repeat=2))
    base = sum(n[a]*(f(a)+K(a,1,1)-constant(G[a])) for a in TYPES) - constant(F0)
    antipodal = 2*(f(0)+K(0,-1,-1)+2*K(0,1,-1))
    return base+k*antipodal


def polynomials(blocks):
    F,E,c,G,F0 = blocks
    z4,z5 = zonal(4),zonal(5)
    print("S^3 and S^4 harmonic recurrences and normalization checked through degree 12")
    q = [basis4(row,j) for j,row in enumerate(z4)]
    zden = lcm(*(x.denominator for row in z5 for x in row), Q_SCALE)
    scale = ROUND*zden
    def rd(x):
        return (x*ROUND)//1
    @cache
    def ordered3(a,b,h):
        out=defaultdict(int)
        out[0,0,0]=rd(G[a][b][h])*zden
        for j,B in enumerate(q):
            side=D-j+1
            for i,l in product(range(side),repeat=2):
                val=rd(F[a,j][side*b+i][side*h+l])*(zden//Q_SCALE)
                for (u,v,t),w in B.items():
                    out[u+i,v+l,t]+=val*w
        return out
    def pair(a,b):
        out=defaultdict(int)
        for i,h in ((a,b),(b,a)):
            out[0,]+=rd(F0[i][h])*zden
            for j in range(1,D+1):
                val=rd(E[j][i][h]) if j%2==0 else (rd(c[j]) if i==h==1 else 0)
                for r,x in enumerate(z5[j]):
                    out[j-2*r,]+=val*int(x*zden)
        for i,h,l in product((0,1),repeat=3):
            if i==h==l:
                continue
            for (u,v,t),w in ordered3(*[(a,b)[r] for r in (i,h,l)]).items():
                out[(i!=h)*u+(i!=l)*v+(h!=l)*t,]+=w
        return out
    def triple(labels):
        out=defaultdict(int)
        # Coordinate order chosen as opposite edges: yz,xz,xy.
        for i,h,l in permutations(range(3)):
            for (u,v,t),w in ordered3(labels[i],labels[h],labels[l]).items():
                exp=[0,0,0]
                exp[l],exp[h],exp[i]=u,v,t
                out[tuple(exp)]+=w
        return out
    def lower(poly):
        # Each |K-K_rounded| <= (1+1²+...+13²)/ROUND on the Gram region
        # by |Q_j|<=1. The analogous bound on f is 13/ROUND.
        require(max(6*820,2*13+6*820)<=5000, "roundoff")
        result={e:-w for e,w in poly.items() if w}
        result[(0,)*len(next(iter(poly)))]-=5000*zden
        return result
    for a,b in combinations_with_replacement(TYPES,2):
        yield T[a]+T[b],lower(pair(a,b)),scale,(int(a==b==1),)
    for labels in combinations_with_replacement(TYPES,3):
        label=''.join(T[i] for i in labels)
        p=triple(labels)
        if labels[:2]==(0,0):
            # x=-y, hence (yz,xz,xy)=(-s,s,-1).
            anti=defaultdict(int)
            for (u,v,t),w in p.items():
                anti[u+v,]+=w*(-1)**(u+t)
            yield label+' slice',lower(anti),scale,(0,)
        yield label,lower(p),scale,tuple(int(labels[(i+1)%3]==labels[(i+2)%3]==1) for i in range(3))


@cache
def conversion(n,edge,extra,motion):
    # x^j on [lo,hi] has Bernstein coefficient i given by
    # [z^i](lo+hi*z)^j (1+z)^(n-j) / C(n,i).
    wide=edge==0
    s=Q(1,2)+extra+motion*edge
    unit=s.denominator
    lo,hi = (-unit if wide else -s.numerator),s.numerator
    h=lcm(*(comb(n,i) for i in range(n+1)))
    A=np.empty((n+1,n+1),dtype=object)
    for i,j in product(range(n+1),repeat=2):
        A[i,j]=sum(comb(j,t)*lo**(j-t)*hi**t*comb(n-j,i-t) for t in range(min(i,j)+1))*(h//comb(n,i))*unit**(n-j)
    return A,h*unit**n


def bern(poly,den,edges,n,extra,motion,upper=False):
    B=np.zeros((n+1,)*len(edges),dtype=object)
    for e,w in poly.items():
        B[e]=w
    for axis,w in enumerate(edges):
        A,h=conversion(n,w,extra,motion)
        B=np.moveaxis(np.tensordot(A,B,axes=(1,axis)),0,axis)
        den*=h
    B= -((-B*GRID)//den) if upper else (B*GRID)//den
    # Every later midpoint sum is bounded by twice the initial max.
    require(int(np.max(abs(B))) < 2**61, "int64 split safety")
    return B.astype(np.int64)


def halves(array,axis):
    # Directed midpoint de Casteljau. For the upper enclosure use -det
    # throughout, so that every division rounds down.
    A=np.moveaxis(array,axis,0)
    L=np.empty_like(A)
    R=np.empty_like(A)
    for i in range(len(A)):
        L[i],R[-1-i]=A[0],A[-1]
        if len(A)>1:
            A=(A[:-1]+A[1:])//2
    return np.moveaxis(L,0,axis),np.moveaxis(R,0,axis)


def multiplier(B,C):
    # B <= -Phi, C <= -det at the Bernstein coefficient level
    # (B bounds a polynomial proxy for -Phi on feasible points).
    # For B+lambda*C > 0 the nonpositive B entries force a lower
    # endpoint for lambda. Compute it exactly. Strictly improve it by
    # a small dyadic epsilon and test all entries using Python integers.
    mask=B<=0
    if C[mask].min()<=0:
        return False
    j,k=0,1
    for x,y in zip(B[mask].tolist(),C[mask].tolist()):
        if -x*k>y*j:
            j,k=-x,y
    j,k=j*(1<<35)+k,k*(1<<35)
    return all(x*k+y*j>0 for x,y in zip(B.ravel().tolist(),C.ravel().tolist()))


def cover(name,poly,scale,wide,extra,motion):
    # Number of P endpoints on each edge. The two P in a slice are
    # antipodes, so its single free coordinate concerns P and the third type.
    edge_counts={"PP":(2,),"PU":(1,),"UU":(0,),"PPP slice":(2,),"PPU slice":(1,),
                 "PPP":(2,2,2),"PPU":(1,1,2),"PUU":(0,1,1),"UUU":(0,0,0)}
    edges=edge_counts[name]
    require(tuple(int(w==0) for w in edges)==wide,"domain")
    det={(0,0,0):1,(1,1,1):2,(2,0,0):-1,(0,2,0):-1,(0,0,2):-1}
    n=max(max(e) for e in poly)
    B=bern(poly,scale,edges,n,extra,motion)
    C=-bern(det,1,edges,n,extra,motion,upper=True) if len(wide)>1 else None
    stack=[(B,C,0)]
    plain=outside=mult=split=0
    while stack:
        B,C,d=stack.pop()
        if B.min()>0:
            plain+=1
        elif C is not None and C.min()>0:
            outside+=1
        elif C is not None and multiplier(B,C):
            mult+=1
        else:
            require(d<45 and split<100000, name+" inconclusive")
            axis=d%len(wide)
            halvesC=halves(C,axis) if C is not None else (None,None)
            stack.extend((b,c,d+1) for b,c in zip(halves(B,axis),halvesC))
            split+=1
    require(plain+outside+mult==split+1, "incomplete tree")
    print(f"{name:10s} strict sign proved  leaves {plain=} {outside=} {mult=}")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extra",type=Q,default=Q(0),help="certify up to 1/2 plus this rational")
    parser.add_argument("--snap",action="store_true",help="certify six near pairs at t <= -1 + 10^-10")
    opts=parser.parse_args()
    extra=opts.extra
    motion=Q(1,160000) if opts.snap else Q(0)
    require(0<=extra and extra+2*motion<Q(1,2),"angle range")
    print("ceilings UU PU PP",*(Q(1,2)+extra+i*motion for i in range(3)))
    blocks=read_blocks(load())
    m6,m5=exact_count(blocks,6),exact_count(blocks,5)
    require(Q('-0.373200')<m6<Q('-0.373199'), "count did not exclude six")
    require(m5>0, "recheck five")
    print(f"count k=6 in (-0.373200,-0.373199), k=5 in [{m5//1},{m5//1+1})")
    for args in polynomials(blocks):
        cover(*args,extra,motion)
    print("PASS for 43 points with at least 6 antipodal pairs. The count fails for 5.")
    if opts.snap:
        eta,rho=Q(1,10**10),Q(1,140000)
        require(4-2*eta>(2-rho**2)**2 and 2-rho**2>0, "midpoint displacement")
        require(Q(49,100)+rho<Q(1,2), "far interactions")
        require(1-Q(49,100)**2<Q(7,8)**2 and rho*Q(7,8)==motion, "near interactions")
        require(8*eta<1, "near pairs disjoint")
        print("PASS at most five pairs with t <= -1 + 10^-10 in any 43-point kissing code.")
