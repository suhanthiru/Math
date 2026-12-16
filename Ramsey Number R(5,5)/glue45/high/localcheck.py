"""Explicit subset audit of labelled local graphs. Does not prove completeness."""
from collections import Counter
from itertools import combinations
import sys
def verify(line):
    n,k,part,private,*g=map(int,line.split())
    assert len(g)==n and n in (20,21)
    assert all(0<=r<1<<n and not r>>i&1 and all((r>>j&1)==(g[j]>>i&1) for j in range(i)) for i,r in enumerate(g))
    v=range(n)
    assert not any(all(g[i]>>j&1 for i,j in combinations(s,2)) for s in combinations(v,4))
    assert not any(all(not (g[i]>>j&1) for i,j in combinations(s,2)) for s in combinations(v,5))
    cnt=[0]*n
    for a in combinations(v,3):
        if all(g[i]>>j&1 for i,j in combinations(a,2)):
            for i in a:cnt[i]+=1
    ds=[r.bit_count() for r in g]
    assert max(ds)==k==ds[0] and min(cnt)>=18
    return tuple(sorted(zip(ds,cnt)))
for f in sys.argv[1:]:
    out=Counter(verify(l) for l in open(f))
    print(f,'labelled rows',out.total(),'different degree-triangle lists',len(out))
    for v,m in out.most_common(4):
        print(m,sorted(Counter(v).items()))
