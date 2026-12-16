"""Test unequal step matrices in the presence of gaps.

This is a local feasibility search with exact verification of successes.
A failed local test only excludes this extension, not the TSP conjecture.
"""
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from math import gcd,lcm
from collections import Counter,defaultdict
from functools import reduce
import argparse,sys,time
import os
os.environ['OMP_NUM_THREADS']=os.environ['OPENBLAS_NUM_THREADS']='1'

def require(ok,*args):
    if not ok:raise ValueError(args)
states=list(product(range(3),range(2),range(2)))
def outside(k):
    s,i,j=states[k]
    return (i if s else 1-i,i,j if s else 1-j,j)

def inequalities(minimum,far=2,extras=1):
    # layer flow A and B, orientation group labels with 1 the smaller mass
    # 12 states, first 4 single, middle 4 double and last 4 gap
    R=[]
    def row(C,D=(0,)*8):
        z=[*C,*D];d=lcm(*(v.denominator for v in z))
        R.append([int(v*d) for v in z])
    row([far]*4+[-2*far]*4+[(6-2*far)]*4)
    for a in range(4):
        row([-3*outside(i)[a] for i in range(12)],
            [4*int((j//2 if j<4 else 2+j%2)==a) for j in range(8)])
    # A separated pair of endpoints needs at least two outside
    # incidences at either end. An intact even row needs two overall.
    if extras:
        row([1]*4+[1,1,1,-2]+[-2]*4)
        for r in (1,2):row([1]*4+[4-6*s[r] for s in states[4:8]]+[-2]*4)
    if extras>=2: # necessary even when all rails and rungs are unrestricted up to two
        # For a named terminal group with weight b, the opposite state has mass 1-b.
        # A positive rung can be odd only in the XOR of its two incident bits.
        for a in range(4):
            row([3*outside(i)[a]-2 for i in range(12)],
                [4*int((j//2 if j<4 else 2+j%2)==(a^1)) for j in range(8)])
    for which in range(3):
        h=[int(j<4 and j//2==1) if which==0 else int(j<4 and j%2) if which==1 else int(j>=4 and j%2) for j in range(8)]
        if extras==4 and which==1:
            row([1]*4+[-2]*8,[8*x for x in h])
        else:
            lo=F(1,2) if extras==3 and which!=1 else minimum
            if lo:row([-lo]*12,h)
        row([1]*12,[-2*b for b in h])
    return R

def vertices(minimum,far=2,extras=1,verbose=True):
    X=[]
    for i in range(12):
        for a,b,c in product(range(2),repeat=3):
            x=tuple(int(j in (i,12+a*2+b,16+b*2+c)) for j in range(20))
            X.append((x,sum((1-v)<<j for j,v in enumerate(x))))
    for j,r in enumerate(inequalities(minimum,far,extras)):
        hit=1<<(20+j);good=[];bad=[];Z=[];bits=[0]*(20+j)
        for i,(x,T) in enumerate(X):
            v=sum(a*b for a,b in zip(x,r))
            if v>=0:Z.append((x,T|(hit if not v else 0)))
            if v>0:good.append((x,T,v))
            if v<0:bad.append((x,T,v))
            U=T
            while U:
                b=U&-U;U-=b;bits[b.bit_length()-1]|=1<<i
        for x,A,a in good:
            for y,B,b in bad:
                C=A&B
                if C.bit_count()<15:continue
                v=-1;s=C
                while s:
                    h=s&-s;s-=h
                    v&=bits[h.bit_length()-1]
                if v.bit_count()!=2:continue
                body=tuple(a*t-b*u for t,u in zip(y,x))
                d=reduce(gcd,body)
                Z.append((tuple(t//d for t in body),C|hit))
        X=Z
        if verbose:print('rays',j+1,len(X),flush=True)
    V=sorted(x for x,T in X)
    require(len(set(V))==len(V))
    return V

def terms(k,A,B):
    s,i,j=states[k]
    def opts(ar):
        if s==2:yield ()
        yield from combinations_with_replacement(ar,2 if s else 1)
    for u,v in product(opts(A),opts(B)):
        if not u and not v:continue
        groups=[0]*4
        for e in u+v:
            a=2*(e>=4);groups[a]^=(e//2)%2;groups[a+1]^=e%2
        a,b,c,d=groups
        R=[i^a^(s!=0),b^c^(s!=0),d^j^(s!=0)]
        yield u+v,R

def solve(point):
    import numpy as np
    from scipy.optimize import linprog
    mass=sum(point[:12])
    active=[i for i,c in enumerate(point[:12]) if c]
    weights=[point[k] for k in active]
    M=[];indices=[]
    A=[j for j in range(4) if point[12+j]]
    B=[j for j in range(4,8) if point[12+j]]
    for k in active:
        for L,R in terms(k,A,B):
            M.append([int(k==j) for j in active]+[3*L.count(e) for e in range(8)]+[3*z for z in R])
            indices.append((k,L,[1+c for c in R]))
    U=np.array(M).T; m=len(active);rhs=weights+[4*q for q in point[12:]]+[mass]*3
    opt=linprog(np.zeros(len(indices)),A_eq=U[:m],b_eq=rhs[:m],A_ub=U[m:],b_ub=rhs[m:],method='highs')
    if not opt.success:return None
    w=[F(float(x)).limit_denominator(100000) for x in opt.x]
    d=lcm(*(q.denominator for q in w))
    w=[int(x*d) for x in w];require(min(w)>=0)
    for j,b in enumerate(rhs):
        val=sum(x*row[j] for x,row in zip(w,M))
        require(val==b*d if j<m else val<=b*d)
    return [[c,*ix] for c,ix in zip(w,indices) if c]

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('minimum',type=F)
    a.add_argument('--far',type=int,default=2)
    a.add_argument('--extras',type=int,default=1)
    a.add_argument('--all',action='store_true')
    a.add_argument('--output')
    t=a.parse_args()
    start=time.perf_counter()
    V=vertices(t.minimum,t.far,t.extras)
    result=[];miss=0
    for j,x in enumerate(V):
        rows=solve(x)
        if rows is None:
            if miss<5:print('NOT_LIFTED',j,x,flush=True)
            miss+=1
            if not t.all:break
        else:result.append((x,rows))
    print('GAP_STRIP',t.minimum,t.far,t.extras,'vertices',len(V),'covered',len(result),'failed',miss,'seconds',round(time.perf_counter()-start,2))
    if t.output and not miss:
        import json,gzip
        raw=''.join(json.dumps(r,separators=(',',':'))+'\n' for r in result).encode('ascii')
        if t.output.endswith('.gz'):raw=gzip.compress(raw,mtime=0)
        from pathlib import Path
        Path(t.output).write_bytes(raw)
