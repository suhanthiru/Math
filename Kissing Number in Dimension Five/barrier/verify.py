"""All-degree three-point obstruction. Integer determinants, rational tails.
Usage: python barrier/verify.py [barrier/trial44.5_15.json]
"""
import json, math, sys
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path

def require(b,*msg):
    if not b: raise ValueError(msg)

def pd(mat, tag):
    """Sylvester criterion by fraction-free symmetric elimination."""
    n=len(mat)
    require(all(len(r)==n for r in mat) and mat==list(map(list,zip(*mat))), "shape",tag)
    prev=1
    for i in range(n):
        pivot=mat[i][i]
        require(pivot>0,tag,"pivot",i)
        for j in range(i+1,n):
            for k in range(j,n):
                q,r=divmod(pivot*mat[j][k]-mat[i][j]*mat[i][k],prev)
                require(r==0,tag,"division")
                mat[j][k]=q
        prev=pivot

def verify(path):
    data=json.loads(Path(path).read_text(),parse_float=Q)
    N=Q(data["N"])
    require(N>=44, "target")
    p,q=N.numerator,N.denominator
    a,b=p-q,p-2*q
    T=list(map(Q,data["grid"]))
    n=len(T)
    require(n>0 and sorted(set(T))==T and T[0]>-1 and T[-1]<=Q(1,2), "grid")
    L=math.lcm(*(t.denominator for t in T))
    X=[int(t*L) for t in T]
    R=[L**2-x*x for x in X]
    A=[0]*n
    B=[[0]*n for _ in T]
    terms=[]
    tail=[0]*n
    for i,j,k,h in data["triples"]:
        require(all(type(s)==int for s in (i,j,k,h)) and 0<=i<=j<=k<n and h>0, "weights")
        for u,v,w in set(permutations((i,j,k))):
            c=X[w]*L-X[u]*X[v]
            z=R[u]*R[v]
            det=z-c*c
            require(det>0,"domain",u,v,w)
            A[u]+=h
            B[u][v]+=h
            # strictly upper round 1000/sqrt(1-s^2), where s=c/sqrt(z)
            tail[u]+=h*(1+math.isqrt((10**6*z)//det))
            if u<=v: terms.append((u,v,h,2*c,z))
    W=sum(A)
    require(min(A)>0, "marginals")
    require([sum(row) for row in B]==A and B==list(map(list,zip(*B))),"marginals")
    if N==44:
        counts=data["hist"]
        for row in counts:
            require(len(row)==n+1 and all(type(t)==int and t>=0 for t in row),"histogram")
            require(sum(row[:-1])==43 and T[-1]==Q(1,2) and row[-2]<=14,"counts")
        H=sum(row[-1] for row in counts)
        require(H*43*42==W,"histogram mass")
        for i in range(n):
            require(sum(row[-1]*row[i] for row in counts)*42==A[i],"mean")
            for j in range(n):
                require(sum(row[-1]*row[i]*(row[j]-(i==j)) for row in counts)==B[i][j],"factorial moment")
        print("integer histogram check",len(counts),"rows")
    # a_i = (N-1) A_i/W ; b_ijk = (N-2)(N-1) weight_ijk/W
    cov=[[W*(b*B[i][j]+(q*A[i] if i==j else 0))-a*A[i]*A[j]
          for j in range(n)] for i in range(n)]
    require(all(sum(row)==0 for row in cov),"k=0 null vector")
    pd([row[:-1] for row in cov[:-1]],"k=0 covariance")
    print("N",N,"support",n,"unordered rows",len(data["triples"]),"ordered mass",W,flush=True)
    # The degree k+1 residual norm at each grid point is nonincreasing in k.
    old=[Q(1)]*n
    now=T
    for k in range(1,1001):
        require(q*W+a*sum(A[i]*now[i] for i in range(n))>0,"Schoenberg",k)
        if all(a*a*(y*y+(t*y-x)**2/(1-t*t))<q*q for x,y,t in zip(old,now,T)):
            print("Schoenberg checked through",k,"then energy bound",flush=True)
            break
        old,now=now,[((2*k+3)*t*y-k*x)/(k+3) for x,y,t in zip(old,now,T)]
    else: raise ValueError("energy tail")
    K=max((b*z)//(q*1000*h) for h,z in zip(A,tail))
    print("projection tail from k =",K,flush=True)
    require(0<K<2000,"tail",K)
    # integer congruence for degree k: multiply row and col i by R_i^(k/2).
    f0=[1]*len(terms)
    f1=[v[3] for v in terms]
    for k in range(1,K):
        M=[[0]*n for _ in T]
        for i in range(n): M[i][i]=(k+1)*q*A[i]*R[i]**k
        for l,(i,j,h,c,z) in enumerate(terms):
            M[i][j]+=b*h*f1[l]
            M[j][i]=M[i][j]
            f0[l],f1[l]=f1[l],c*f1[l]-z*f0[l]
        pd(M,("projection",k))
    print("PASS all degrees, including covariance and diagonal-dominance tail")

if __name__=="__main__":
    for name in sys.argv[1:] or [Path(__file__).with_name(s) for s in ("counts44.json","trial44.7_15.json")]:
        verify(name)

