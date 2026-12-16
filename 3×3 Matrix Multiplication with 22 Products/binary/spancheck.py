"""Independent low-dimensional checks for paired-span assertions.

For each chosen orientation find the rank-one points by testing all
511 right vectors, and find *all* elements of matrix rank at most two
in the span by kernels on a four-dimensional probe. Enumerate relevant
hyperplanes using a separate incidence calculation, and test each possible
W center by solving a linear equation in ambient 81-space. This samples
the oriented algorithms, while spanproof.py provides the full replay.
"""
import argparse,struct
from collections import Counter
from itertools import combinations
from crosslift import *
from upper import rotate

def read(idx):
    k,h=divmod(idx,3)
    with Path(__file__).with_name("schemes.bin").open('rb')as f:
        f.seek(138*k);x=struct.unpack('<69H',f.read(138))
    s=rotate(list(zip(x[::3],x[1::3],map(tr,x[2::3]))),h)
    assert len(verify(s,[]))==23
    return s

def low(ps):
    # A probe in the C argument. Rust uses a 5-space in B.
    found={}
    for u,v,piv,free in Probe(ps).tests:
        for m in span(free)[1:]:
            if m in found:continue
            z=coordinates(ps,m)
            if rank_at_most_two(z):found[m]=z
    simple={m:rankone(z)for m,z in found.items()if rankone(z)}
    el,_=eliminator(ps)
    check={}
    for c in range(1,512):
        a=[pair(1<<j,c)for j in range(9)]
        _,ker=eliminator(ps+a)
        for x in span(ker)[1:]:
            m=x%2**23;b=x>>23
            assert b and solve(el,pair(b,c))==m
            check[m]=(b,c)
    assert simple==check
    return simple,{m:z for m,z in found.items() if m not in simple}

def tangent_tests(P,table,known,pairs,twos,dim,count):
    # P is a coordinate list of generators of the simple span F.
    # table is the list of nonzero cosets of H/F as actual 81-bit
    # matrices, obtained directly from target slices.
    F=[coordinates(pairs,m)for m in P]
    base={coordinates(pairs,m):q for m,q in known.items()}
    lifts={}
    for x in table:
        v=F+[x]
        e,_=eliminator(v)
        lifts[x]=[(m,w)for m,w in twos.items()if solve(e,w)is not None and
                  solve(e,w)>>len(F)]
    def tang(q):
        b,c=q
        return [pair(1<<j,c)for j in range(9)]+[pair(b,1<<j)for j in range(9)]
    def test(q,u,x,z=0):
        count['equations']+=1
        E,_=eliminator(F+list(u)+tang(q))
        assert solve(E,x^z)is None,(q,x,z)
    if dim==1:
        for q in base.values():test(q,[],table[0])
        return
    loc={}
    for x,rows in lifts.items():
        if not rows:continue
        rem=next(t for t in table if x!=t)
        for m,w in rows:
            out=[]
            for spl in splits(w):
                for b,c in spl:
                    z=pair(b,c)
                    if z in base:continue
                    out.append(z)
                    if dim==2:test((b,c),[x],rem)
                    else:loc.setdefault((b,c),set()).add(x)
            if dim==2:
                for q in base.values():
                    test(q,[x],rem)
                    for z in out:test(q,[x],rem,z)
    if dim==3:
        for q,X in loc.items():
            for x,y in combinations(X,2):
                w=next(t for t in table if t not in (x,y,x^y))
                test(q,[x,y],w)

def run(idx):
    s=read(idx);A,B,C=zip(*s)
    ps=[pair(b,c)for _,b,c in s]
    assert len(basis(ps))==23
    one,two=low(ps);cnt=Counter(simple=len(one),ranktwo=len(two))
    raw=[target(1<<j)for j in range(9)]
    _,dep=eliminator(A);assert len(dep)==14
    # Each simple point is a coordinate hyperplane on functionals.
    small={}
    for l in span(dep)[1:]:
        p=[v for v in one if not dot(v,l)]
        if len(p)<18:continue
        d=len(basis(p));assert d<=21
        if d>=18:small[l]=set(p)
    cnt['forms']=len(small)
    def check(allowed,dim):
        P=basis(allowed)
        if len(P)+dim!=22-(dim>1):return
        F=[coordinates(ps,m)for m in P]
        piv,null=eliminator(F+raw)
        if len(piv)!=len(F)+dim:return
        tab=[];U=F.copy()
        for r in raw:
            if len(basis(U+[r]))>len(U):U.append(r);tab.append(r)
        tab=span(tab)[1:]
        assert len(tab)==(1<<dim)-1
        cnt[dim]+=1
        # Any of the three tags can have multiple representatives.
        tangent_tests(P,tab,{p:one[p]for p in allowed},ps,two,dim,cnt)
    for l,f in small.items():check(f,1)
    for a,b in combinations(sorted(small),2):
        if b>=a^b or a^b not in small:continue
        p=small[a]&small[b]
        if len(p)<18:continue
        dim=21-len(basis(p))
        if dim in (2,3):check(p,dim)
    print(idx,cnt,flush=True);return cnt

if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser();p.add_argument('ids',nargs='*',type=int)
    a=p.parse_args()
    for j in a.ids or [0,1,2,523,5287,148806,192476]:run(j)
