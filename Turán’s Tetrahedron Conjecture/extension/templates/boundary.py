"""Search for rational PSD witnesses in the unresolved records."""
from fractions import Fraction as R
from itertools import combinations,product,permutations
from cases import *
def decompose(t,w):
    n=sum(w)
    Q=[[5*n-9*sum(u*t.table[a,b,j] for j,u in enumerate(w)) for b in V] for a in V]
    if any(sum(u*v for u,v in zip(w,row)) for row in Q):return None
    pivots=[]
    B=[[R(v) for v in row] for row in Q]
    for a in V:
        x=B[a][a]
        if x<0:return None
        if x:
            pivots.append(x)
            B=[[B[i][j]-B[i][a]*B[a][j]/x for j in V] for i in V]
        elif any(B[a]):return None
    plus=next((i for i,row in enumerate(Q) if min(row)>=0 and max(row)>0),None)
    return tuple(pivots),plus
def sums(n,k):
    if k==1:yield (n,);return
    for i in range(n+1):
        for v in sums(n-i,k-1):yield (i,)+v
def cycrestrict(t,R):
    R=frozenset(R)
    cores=[u for u,s in t.stations if set(u)<=R and all(s[i]==5 for i in R)]
    return set().union(*cores)==R
def search(t,maxden=12):
    faces=[r for h in range(3,7) for r in combinations(V,h) if cycrestrict(t,r)]
    for n in range(3,maxden+1):
        for r in faces:
            for count in sums(n-len(r),len(r)):
                w=[0]*7
                for i,c in zip(r,count):w[i]=c+1
                if sum(w[i]*w[j]*t.table[0,i,j] for i in V for j in V)*9!=5*n*n:continue
                q=decompose(t,w)
                if q is not None:return tuple(w),q
    return None
if __name__=='__main__':
    import sys
    for i,d,e,mode,h in read_cases(*sys.argv[1:]):
        if mode!=-1:continue
        t=Template(d,e)
        print(i,d,e,search(t))
