"""Discover inclusion-minimal non-extensions of a Paley graph."""
from itertools import combinations,permutations
from pathlib import Path
from functools import lru_cache
from collections import Counter
def adj(a,i,j):
    if i<j:i,j=j,i
    return i!=j and a>>(i*(i-1)//2+j)&1
def sub(a,U):
    return sum(1<<(i*(i-1)//2+j) for i in range(len(U)) for j in range(i) if adj(a,U[i],U[j]))
@lru_cache(None)
def key(n,a):return min(sub(a,u) for u in permutations(range(n)))
def read(f):
    for l in Path(f).read_text().splitlines():
        if l and l[0].isdigit():yield l.split()
def listbad(n):
    return {int(x[1]) for x in read(f'order{n}.log') if not int(x[7])+int(x[n+7])}
def contains(n,a,m,items):
    return any(key(m,sub(a,u)) in items for u in combinations(range(n),m))
if __name__=='__main__':
    bad={}
    for n in (4,5,6):
        v=listbad(n)
        keep=sorted(h for h in v if not any(contains(n,h,m,failed) for m,failed in bad.items()))
        bad[n]=set(keep)
        print(n,len(v),len(keep),'minimal',keep)
        for h in keep:print(h,[(i,j) for i,j in combinations(range(n),2) if adj(h,i,j)])
    # All labelled 7-vertex possibilities, up to relabelling.
    shapes=set()
    for r in read('order6.log'):
        if int(r[1]) in listbad(6):continue
        for h in range(64):
            a=int(r[1])+(h<<15)
            if contains(7,a,4,{0}) or any(contains(7,a,m,fail) for m,fail in bad.items()):continue
            shapes.add(key(7,a))
    print('7 extensions structurally possible',len(shapes),sorted(shapes))
    print('observed on P+7')
    known=set()
    for line in Path('../../upper/shapes.csv').read_text().splitlines()[1:]:
        cols=line.split(',')[0].split('/')
        n=7
        h=sum(1<<(i*(i-1)//2+j) for i in range(n) for j in range(i) if cols[i][j]=='1')
        known.add(key(n,h))
    print('known',len(known),'missing',known-shapes,'extra',shapes-known)
