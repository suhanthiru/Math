"""Check a necessary tangent condition on each binary residual signature."""
from itertools import product
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

def basis(vec):
    table={}
    for v in vec:
        while v:
            i=v.bit_length()-1
            if i not in table:
                table[i]=v
                break
            v ^= table[i]
    return tuple(table.values())

@lru_cache(None)
def columns(k,rel):
    out=[]
    for i in range(k):
        r=(rel>>(8*i))&255
        if not r:
            out.append(1<<i)
        else:
            assert r.bit_length()==i+1
            v=0
            for j in range(i):
                if (r>>j)&1: v^=out[j]
            assert v
            out.append(v)
    return tuple(out)

def span(vec):
    pts=[0]
    for v in vec:
        pts.extend([z^v for z in pts])
    return pts

# Binary row i occupies bits 8*i,...,8*i+7. Nonzero rows must all agree.
@lru_cache(None)
def simple(m):
    p=0
    q=0
    i=0
    while m:
        b=m&255
        if b:
            if q and b!=q: return None
            p|=1<<i
            q=b
        m>>=8
        i+=1
    return (p,q) if p else None

def tangent(m,p,q):
    # Subtract p tensor the pivot row, and require the result in V tensor q.
    row=(m>>(8*(p.bit_length()-1)))&255
    while m or p:
        if ((m&255)^(row if p&1 else 0)) not in (0,q): return False
        m>>=8
        p>>=1
    return True

@lru_cache(None)
def expand(x):
    return sum(1<<(8*i) for i in range(8) if x>>i&1)

def standard_test(space,k):
    atoms=[m for m in space if simple(m)]
    ab=basis(atoms)
    if len(ab)!=k-2: return 'rank-one span'
    others=set(space)-set(span(ab))
    if not any(tangent(m,*simple(p)) for p in atoms for m in others):
        return 'tangent'
    return None

def extensions(sb,b,c,k):
    # If the slice space is a hyperplane in S', at least one of the k-2
    # independent simple matrices lies outside: otherwise all of the
    # slice space would have a simple basis and the tensor would cost k-2.
    space=span(sb)
    used=set(space)
    atoms=[x for x in space if simple(x)]
    target=k-2-len(basis(atoms))
    assert target>0
    for p in span(basis(b))[1:]:
        for q in span(basis(c))[1:]:
            m=expand(p)*q
            if m in used: continue
            coset=[m^x for x in space]
            used.update(coset)
            if sum(simple(x) is not None for x in coset)<target: continue
            if not standard_test(space+coset,k): return True
    return False

def necessary(cols):
    k=len(cols[0])
    sat=any(len(basis(a))==k-1 for a in cols)
    for i in range(3):
        a,b,c=cols[i],cols[i-2],cols[i-1]
        if sat and len(basis(a))!=k-1: continue
        sliced=[0]*k
        for x,y,z in zip(a,b,c):
            pair=expand(y)*z
            while x:
                sliced[x.bit_length()-1]^=pair
                x^=1<<(x.bit_length()-1)
        sb=basis(sliced)
        if sat:
            assert len(sb)==k-1
            tag=standard_test(span(sb),k)
            if tag: return tag
        else:
            assert len(sb)==k-2
            if not extensions(sb,b,c,k): return 'hyperplane'
    return 'unresolved'

def verify(k):
    tally=Counter()
    residual=[]
    path=Path(__file__).with_name('classes%d.txt'%k)
    for line in path.read_text().splitlines():
        *keys,count=map(int,line.split())
        cols=tuple(columns(k,r) for r in keys)
        tag=necessary(cols)
        tally[tag]+=count
        if tag=='unresolved':
            residual.append((*keys,count))
    print(k,'dependent subsets',sum(tally.values()),dict(tally),'unresolved signatures',len(residual))
    if residual: print(residual[:3])
    return residual
if __name__=='__main__':
    for arg in sys.argv[1:]: verify(int(arg))
