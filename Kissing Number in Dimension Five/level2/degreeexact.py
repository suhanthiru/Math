"""Exact negative test for a replacement of the edge weight.
The same scalar kernel K is used throughout this file. Testing a new
K would require its own proof or witness. Run 'make' only for discovery.
"""
from fractions import Fraction as F
from itertools import combinations,product
from math import lcm,prod
from pathlib import Path
from hashlib import sha256
import sys,gzip,json
import impactexact as ie
from gridcheck import psd

def matrix(A):
    k={3:3,6:4}[len(A)]
    if min(A)<-1 or max(A)>F(1,2):raise ValueError('angle')
    D=lcm(*(v.denominator for v in A))
    G=[[D]*k for i in range(k)]
    for (i,j),v in zip(combinations(range(k),2),A):G[i][j]=G[j][i]=int(v*D)
    if not psd(G):raise ValueError('Gram')
    return G,D
def triple(kernel,G,D):
    blocks,pol,C,eta=kernel
    raw=0
    for i in range(3):
        j,h=sorted({0,1,2}-{i})
        for singleton in (False,True):
            # Two subsets sharing i, or singleton i against pair j,h.
            x,y,z,w=(i,i,j,h) if singleton else (i,j,i,h)
            a,b,c,d=G[x][z],G[x][w],G[y][z],G[y][w]
            t,u=G[x][y],G[z][w]
            X=(a+b+c+d,a+b-c-d,a-b+c-d,a-b-c+d,2*(D+t),2*(D-t),2*(D+u),2*(D-u))
            P=[[v**h for h in range(15)] for v in X]
            H={key:sum(c*prod(P[i][j] for i,j in enumerate(expo)) for c,expo in poly)
               for key,poly in pol.items() if not singleton or (key[1]==key[2]==0)}
            for (a,b),M in blocks.items():
                if singleton and b:continue
                cols=list(product(range((20-a-b)//2+1),range(b%2,a-b+1,2)))
                nc=len(M)-len(cols)
                rows=[(0,0)] if singleton else cols
                for r,(p,m) in enumerate(rows,nc-int(singleton)):
                    for s,(q,n) in enumerate(cols,nc):
                        raw+=2*M[r][s]*H[a,b,m,n]*t**p*u**q*D**(20-a-b-p-q)
    return F(raw,D**20*C*(1<<256))
def coeff(A,d):
    if len(A)==1:
        if not -1<=A[0]<=F(1,2):raise ValueError('sign domain')
        return [F(0)]+[-A[0]**i for i in range(d+1)]
    G,D=matrix(A);k=len(G)
    out=[F(1)]+[F(0)]*(d+1)
    for i,j in combinations(range(k),2):
        r=[G[i][h]-G[j][h] for h in range(k) if h!=i and h!=j]
        val=F((k-2)*r[0]*r[-1],D**2)
        for m in range(1,d+2):
            out[m]+=val
            val*=F(G[i][j],D)
    return out
def objective(kernel,A):
    if len(A)==1:return F(0)
    G,D=matrix(A)
    if len(A)==3:return triple(kernel,G,D)
    return ie.direct(kernel,[int(v*D) for v in A],D)[0]
def solution(rows):
    n=len(rows[0]);m=len(rows)
    W=[list(r)+[F(i==0)] for i,r in enumerate(zip(*rows))]
    for i in range(m):
        j=next(j for j in range(i,n) if W[j][i])
        W[i],W[j]=W[j],W[i]
        W[i]=[v/W[i][i] for v in W[i]]
        for j in range(n):
            if j!=i:W[j]=[v-u*W[j][i] for v,u in zip(W[j],W[i])]
    return [r[m] for r in W[:m]]
def digest(path):
    return sha256(gzip.decompress(Path(path).read_bytes())).hexdigest()
def verify(path,source,out=''):
    t=json.loads(Path(source).read_bytes());d=t['deg']
    if not 0<=d<=20:raise ValueError('degree')
    if out:
        X=[[F(x) for x in row] for row in t['data']]
        w=solution([coeff(r,d) for r in X])
        t.update(digest=digest(path),data=[[str(x) for x in r] for r in X],weights=[str(v) for v in w])
    X=[[F(x) for x in row] for row in t['data']]
    w=list(map(F,t['weights']))
    if len(w)!=len(X) or min(w)<=0:raise ValueError('multipliers')
    if digest(path)!=t['digest']:raise ValueError('file')
    B=[coeff(r,d) for r in X]
    if [sum(x*y for x,y in zip(w,c)) for c in zip(*B)]!=[1]+[0]*(d+1):raise ValueError('moments')
    K=ie.load(path)
    val=F(0)
    for row,q in zip(X,w):
        R=objective(K,row)
        val+=R*q
        print('row',list(map(str,row)),'weight',float(q),'R',float(R),flush=True)
    if val<=0:raise ValueError('no strict obstruction')
    m=val*10**15//1
    if not m<val*10**15<m+1:raise ValueError('rounding')
    print('strict mean',m,m+1,'over 10^15')
    if d==6 and all(len(A)==6 for A in X):
        v=sum(q*coeff(A,7)[-1] for A,q in zip(X,w))
        print('seventh moment',v,'leading magnitude bound for raw kernel',float(val/v))
        if Path(source).name=='signed14.json' and v!=F(116210184777225,29393491108708352):raise ValueError('seventh moment')
    print('PASS unchanged kernel needs degree at least',d+1,'even for signed weights',all(len(row)>1 for row in X),flush=True)
    if out:Path(out).write_text(json.dumps(t,sort_keys=True,separators=(',',':')),encoding='ascii')
if __name__=='__main__':verify(*sys.argv[1:])
