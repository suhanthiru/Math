"""Auxiliary two-class sampling for full transversals.
Each within-class pair gets a bit 1 if its possible extensions are in
the other sampled class, and a bit 0 if they are in the third class.
The actual cross triples may be any subset of the permitted ones.
"""
from collections import Counter,defaultdict
from itertools import permutations,combinations,product
from functools import cache
from math import comb,factorial
from fractions import Fraction
from pathlib import Path
import sys,time
start=time.monotonic()
def log(*a):print('%7.2f'%(time.monotonic()-start),*a,flush=True)
def co(u):return sum(comb(i,j+1) for j,i in enumerate(sorted(u)))
def P(i,j):return 1<<co((i,j))
def T(n,*u):return 1<<(comb(n,2)+co(u))
def records(n):return (1<<comb(n,2))-1
@cache
def subsets(n,s):return tuple(combinations(range(n),s))
@cache
def images(a,b,i,j):
    return tuple(x+y for x in permutations(range(a),i) for y in permutations(range(a,a+b),j))
@cache
def maps(n,p):
    m=len(p)
    return tuple((P(i,j),P(p[i],p[j])) for i,j in subsets(m,2))+tuple((T(m,i,j,k),T(n,p[i],p[j],p[k])) for i,j,k in subsets(m,3))
def restrict(n,g,p):return sum(i for i,j in maps(n,p) if g&j)
@cache
def canon(a,b,g):
    return min(restrict(a+b,g,p) for p in images(a,b,a,b))
def stream(a,b):
    n=a+b
    pairs=[P(i,j) for i,j in subsets(n,2) if (i<a)==(j<a)]
    triples=[]
    for i,j,k in subsets(n,3):
        need=P(i,j) if i<j<a<=k else P(j,k) if i<a<=j<k else 0
        triples.append((T(n,i,j,k),need))
    tetra=[sum(T(n,*s) for s in combinations(v,3)) for v in subsets(n,4)]
    out=[]
    for bits in range(1<<len(pairs)):
        red=sum(x for i,x in enumerate(pairs) if bits>>i&1)
        if canon(a,b,red)!=red:continue
        orbit=[p for p in images(a,b,a,b) if restrict(n,red,p)==red]
        may=sum(x for x,y in triples if not y or red&y)
        banned=[z for z in tetra if z&may==z]
        rest=set()
        h=may
        while True:
            if not any(h&z==z for z in banned):rest.add(h|red)
            if not h:break
            h=(h-1)&may
        while rest:
            g=next(iter(rest))
            eq={restrict(n,g,p) for p in orbit}
            out.append(min(eq))
            rest.difference_update(eq)
    return tuple(sorted(out))
class Census:
    def __init__(self,Tops):
        self.Tops=Tops
        self.records={}
        self.boundaries={}
        N=0
        for a,b in Tops:
            v=self.records[a,b]=stream(a,b)
            self.boundaries[a,b]=(N,N+len(v))
            log('list',a,b,len(v))
            N+=len(v)
        self.n=N
    def views(self,a,b):
        for i,j in self.Tops:
            if i>=a and j>=b:yield i,j,False
            if i>=b and j>=a and a+b:yield i,j,True
    def columns(self,a,b,source=None):
        if source is None:source=next(self.views(a,b))
        i,j,rev=source
        maps0=images(i,j,b,a) if rev else images(i,j,a,b)
        if rev:maps0=tuple(p[b:]+p[:b] for p in maps0)
        n=i+j
        for col,g in enumerate(self.records[i,j],self.boundaries[i,j][0]):
            yield col,[restrict(n,g,p) for p in maps0]
    @cache
    def catalog(self,a,b,src):
        rows=defaultdict(dict)
        for j,U in self.columns(a,b,src):
            for g,r in Counter(canon(a,b,x) for x in U).items():
                rows[g][j]=Fraction(r,len(U))
        return rows
    def conditions(self):
        # One distinguished normalized view. All laws on overlapping
        # subpatterns agree, including reversing the ordered class pair.
        from collections import Counter
        a,b=self.Tops[0]
        yield {j:1 for j in range(*self.boundaries[a,b])},1,('norm',)
        for n in range(max(a+b for a,b in self.Tops),0,-1):
            for b in range(n//2+1):
                a=n-b
                views=list(self.views(a,b))
                if not views:continue
                origin=self.catalog(a,b,views[0])
                for v in views[1:]:
                    rows=self.catalog(a,b,v)
                    assert origin.keys()==rows.keys()
                    for g in origin:
                        z=Counter(origin[g]);z.subtract(rows[g])
                        if any(z.values()):yield dict(z),0,(a,b,views[0],v,g)
                if b==0 and a>=2:
                    for g in origin:
                        other=canon(a,0,g^records(a))
                        assert other in origin
                        if g>=other:continue
                        z=Counter(origin[g]);z.subtract(origin[other])
                        yield dict(z),0,('flip',a,g)
    def average(self,a,b,op):
        return {j:Fraction(sum(op(v) for v in U),len(U)) for j,U in self.columns(a,b)}
    def objective(self):
        y=Counter(self.average(3,0,lambda g:int(bool(g&T(3,0,1,2)))))
        y.update(self.average(2,1,lambda g:6*int(bool(g&T(3,0,1,2)))))
        return y
if __name__=='__main__':
    A=Census([(4,1),(3,2)])
    log('equalities',sum(1 for _ in A.conditions()))
