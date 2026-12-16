"""Replay the extra finite implications used to classify full-support equality.
Run after check.cjs, which establishes maximal coverage and certifies the trees.
"""
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
from base64 import b64decode
from collections import Counter
from functools import cache
from hashlib import sha256
import gzip
if not __debug__:raise RuntimeError("Run without -O")
data=gzip.decompress(Path(__file__).with_name('cones.txt.gz').read_bytes())
assert sha256(data).hexdigest()=='d825512e56d371d07b51d448f693273752e0800ca951641e2a811ab19edd2868'
special=(6,110715206,768827)

def verify(n,d,e,cert,stats):
    V=range(n)
    arcs={p for i,p in enumerate(permutations(V,2)) if d>>i&1}
    rainbow={p for i,p in enumerate(sorted(combinations(V,3),key=lambda t:t[::-1])) if e>>i&1}
    def a(i,j,k):
        x,y,z=sorted([i,j,k])
        return (x,y,z) in rainbow or (x==y and (x,z) in arcs) or (y==z and (z,x) in arcs)
    cores=sorted(q for q in rainbow if all(sum((i,j) in arcs for j in q)==1 for i in q))
    if set().union(*cores)!=set(V):return
    stats['covered']+=1
    @cache
    def m(u,v,w):
        return sum(a(*p) for p in product(u,v,w))
    def compatible(u,v):
        return m(u,u,v)==m(v,v,u)==15
    for u,v in product(cores,repeat=2):
        assert m(u,u,v)<=15
    # At a flat curvature split BOTH children are optimal combinations.
    # At an anchor split one of them is the designated core.
    if cert[0]!=255:
        for u,v in combinations(cores,2):
            if compatible(u,v):
                for w in cores: assert m(u,v,w)<=15
    else:
        w=tuple(sorted(cert[1:4]))
        assert w in cores
        for u,v in combinations(cores,2):
            if compatible(u,v) and m(w,w,u)==m(w,w,v)==15:
                assert m(u,v,w)<=15
    good=[q for q in cores if all(m(q,q,(i,))==5 for i in V)]
    if set().union(*good)!=set(V):return
    stats['stationary']+=1
    if (n,d,e)==special:
        assert good==[(0,2,5),(1,3,4)] and compatible(*good)
        assert all(not all(a(i,j,k) for i,j,k in combinations(p,3)) for p in combinations_with_replacement(V,4))
        assert all(any(a(i,b,c)!=a(j,b,c) for b,c in product(V,repeat=2)) for i,j in combinations(V,2))
        print('Exceptional template',n,d,e,'stationary cores',good)
        stats['exceptional']+=1
        return
    # Explicit surjection to the directed cyclic palette.
    for image in product(range(3),repeat=n):
        if image[0] or len(set(image))!=3:continue
        def cyclic(i,j,k):
            t=(image[i],image[j],image[k])
            return len(set(t))==3 or any(t.count(b)==2 and (b+1)%3 in t for b in range(3))
        if all(a(*t)==cyclic(*t) for t in combinations_with_replacement(V,3)):
            print('Cyclic refinement',n,d,e,image)
            return
    raise AssertionError((n,d,e))

counts=[Counter() for _ in range(7)]
for line in data.splitlines():
    n,d,e,s=line.split()
    n=int(n)
    counts[n]['records']+=1
    verify(n,int(d),int(e),b64decode(s),counts[n])
for n in range(1,7):
    print(n,dict(counts[n]))
assert [c['stationary'] for c in counts[1:]]==[0,0,1,1,2,5] and counts[6]['exceptional']==1
print("PASS")
