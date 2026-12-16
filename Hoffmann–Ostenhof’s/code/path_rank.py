"""Exact modular rank proofs for words on a path, including the rank drop at seven.

Entries are small integers. A nonzero minor mod 101 is nonzero over Q.
We check the matching upper bound by exhibiting integer kernel vectors.
"""
from itertools import product
from collections import defaultdict
import json
from pathlib import Path

def require(b,*a):
    if not b:raise ValueError(a)

def build(n):
    W=[]
    for d in product((1,2),repeat=n):
        w=[0,1]
        for delta in d:w.append((w[-1]+delta)%3)
        W.append(w)
    A=defaultdict(lambda:[0]*(1<<n))
    for j,w in enumerate(W):
        for i in range(1,n+1):
            m=sum(1<<h for h,a in enumerate(w) if a==w[i])
            A[i,m][j]=1 if w[i-1]==w[i+1] else -1
    return W,dict(sorted(A.items()))

def pivots(A,p):
    rows={};idx=[]
    for key,r in A.items():
        row=[v%p for v in r]
        for i,c in enumerate(row):
            if not c:continue
            if i in rows:row[:]=[(a-c*b)%p for a,b in zip(row,rows[i])]
            else:
                rows[i]=[(v*pow(c,-1,p))%p for v in row];idx.append(key);break
    return idx,rows

def second(n,A):
    # Find a second integral vector by solving modulo a large prime,
    # then lift by bounded scaling. The exact check is over Z.
    p=1000003
    Q=1<<n
    _,R=pivots({**A,'sum':[1]*Q},p)
    i,=set(range(Q))-set(R)
    u=[0]*Q;u[i]=1
    for j in reversed(sorted(R)):
        u[j]=-sum(a*b for a,b in zip(u,R[j]))%p
    for h in range(1,257):
        v=[(a*h+p//2)%p-p//2 for a in u]
        if sum(v)==0 and any(v) and all(sum(x*y for x,y in zip(v,r))==0 for r in A.values()):
            return v
    raise ValueError('lifting failed')

def main():
    cert={}
    for n in range(1,8):
        W,A=build(n)
        ix,r=pivots(A,101)
        require(len(r)==(1<<n)-(1 if n<=6 else 2),'rank',n)
        require(all(sum(a)==0 for a in A.values()),'uniform kernel')
        data={'rows':ix,'columns':sorted(r),'prime':101}
        if n==7:data['other_kernel_vector']=second(n,A)
        print(n,len(W),len(A),len(r),'kernel',len(W)-len(r))
        cert[n]=data
    Path('certificates/path_rank.json').write_bytes((json.dumps(cert,indent=1)+'\n').encode('ascii'))

if __name__=='__main__':main()
