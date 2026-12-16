"""Exact verifier for inequalities from two local neighbour counts.

K<=3 uses a norm bound and K=4 uses strict obtuseness. The other two
cases require the independent sphere certificates aux7, aux8, aux9.
Positive threshold cap bounds require aux15, aux16, aux17 respectively.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations,product
from math import comb
from bisect import bisect_left,bisect_right
from hashlib import sha256
from functools import lru_cache
import sys,json
import numpy as np

ROOT=Path(__file__).resolve().parent
A=F(999,2000)
def need(b,why):
    if not b:raise ValueError(why)

def prove(lo,hi,u,k,A=A):
    need(-1<=lo<=hi<=F(1,2),'interval')
    M,s={F(999,2000):(14,F(1669,5000)),F(12,25):(15,F(351,1000)),F(23,50):(16,F(183,500))}[A]
    need(A>F(1,4) and (F(1,2)-A*A)/(1-A*A)<=s,'cap bound')
    need(u in (M-1,M) and u>=M-int(lo>=A),'excluded neighbour')
    if 0<=k<=3:
        h=k+1
        need(4*h*A*A>(h+1)*(1+hi),'intersection norm')
    elif k==4:need(4*A*A>1+hi,'strict obtuseness')
    elif k in (6,7,8):
        # For t<4A^2-1 use the strict obtuse bound, for larger t the
        # projected cosine is <= (1+t-4A^2)/(1+2t), increasing.
        need(A>F(1,4) and 8*A*A>1 and hi>=4*A*A-1,'monotonicity or branch')
        need((1+hi-4*A*A)/(1+2*hi)<={6:F(1,5),7:F(251,1000),8:F(41,125)}[k],'spherical bound')
    else:raise ValueError(k)

def test(h,i,j,r):
    c,d,t,x,y,z,w=h
    return c+d*(i+j)+t*r+x*(i*(i-1)+j*(j-1))//2+y*i*j+z*(i+j)*r+w*r*(r-1)//2
def parse(path):
    records=json.loads(Path(path).read_bytes())
    threshold=A
    if isinstance(records,dict):
        threshold=F(records['cut']);records=records['tests']
    for b in records:
        l,r,u,k,h=b
        need(type(u)==int and type(k)==int and len(h)==7 and all(type(x)==int for x in h),'format')
        lo=F(l);hi=F(r)
        prove(lo,hi,u,k,threshold)
        for j in range(k+1):
            for x,y in product(range(j,u+1),repeat=2):
                need(test(h,x,y,j)>=0,'negative at '+str((x,y,j,h)))
        b[:2]=lo,hi
    print('valid inequalities',len(records),'limits',sorted({tuple(U[2:4]) for U in records}),flush=True)
    return threshold,records
def stats(path,A=A):
    L=np.load(path,allow_pickle=False)
    X=L['x4'];w=L['w'];N=L['N'].item()
    need(N==43 and type(N)==int and X.shape==(len(w),6),'table')
    need(w.dtype==np.float64 and X.dtype==np.float64,'dyadic input')
    Z=max(float(v).as_integer_ratio()[1] for v in w)
    b=[int(float(v)*Z) for v in w]
    need(min(b)>=0 and sum(b)>0,'masses')
    # Histogram for the marks at the two unlabelled sites, given the
    # inner product of the marked edge. This keeps all weight sums exact.
    bins={}
    ref={}
    for x in np.unique(X):
        t=F(float(x));ref[x]=int(t>=A)
        bins[float(x)]=[0]*16
    e=list(combinations(range(4),2))
    for i,(x,y) in enumerate(e):
        def id(a,b):return e.index(tuple(sorted((a,b))))
        z,l=[j for j in range(4) if j not in (x,y)]
        j,k,r,s=id(x,z),id(y,z),id(x,l),id(y,l)
        for t,v in zip(X,b):
            code=ref[t[j]]+2*ref[t[k]]+4*ref[t[r]]+8*ref[t[s]]
            bins[t[i]][code]+=v
    need(sum(map(sum,bins.values()))==6*sum(b),'normalization')
    return N-2,{F(t):H for t,H in bins.items()}
def twice(bits,h,m):
    x,y,p,q=[(bits>>v)&1 for v in range(4)]
    empty=h[0]
    first=test(h,x,y,x*y)+test(h,p,q,p*q)
    both=test(h,x+p,y+q,x*y+p*q)
    return 2*empty+m*(first-2*empty)+2*comb(m,2)*(both-first+empty)

def check(path,tests,expect=False):
    cut,rec=parse(tests)
    m,bins=stats(path,cut)
    print('threshold',cut)
    print('table',sha256(Path(path).read_bytes()).hexdigest(),'angle values',len(bins))
    TT=sorted(bins);den=12*sum(map(sum,bins.values()))//6
    totals=[]
    for lo,hi,u,k,h in rec:
        v=[twice(b,h,m) for b in range(16)]
        a=0
        for t in TT[bisect_left(TT,lo):bisect_right(TT,hi)]:
            a+=sum(p*q for p,q in zip(bins[t],v))
        totals.append(F(a,den))
    print('negative',sum(q<0 for q in totals),'zero',totals.count(0),'least',min(totals),float(min(totals)))
    for i,(l,r,u,k,h) in enumerate(rec):
        if l==-F(15,64) and r==-F(13,64) and h==[0,0,1,0,0,0,-1]:
            print('J(3-J)/2 test',totals[i],float(totals[i]))
    if expect:need(min(totals)<0,'expected a violated cut')
    else:need(min(totals)>=0,'negative moment')
    print('PASS',('rejection' if expect else 'feasibility'),len(totals),'cut tests')
    return totals
if __name__=='__main__':
    check(sys.argv[1],sys.argv[2],len(sys.argv)>3 and sys.argv[3]=='reject')
