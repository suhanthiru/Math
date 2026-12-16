"""Join the initial independent replay to the ordered list used by the Gram audit.
Also verifies every supplied 21-vertex graph by subset enumeration.
"""
from itertools import combinations
from collections import Counter
import sys
def require(x):
    if not x:raise ValueError('catalogue check')
def load(name):
    graphs=[]
    for row in open(name):
        if not row.strip():continue
        n,*g=map(int,row.split())
        require(n==21==len(g))
        require(all(0<=x<1<<n and x>>i&1==0 for i,x in enumerate(g)))
        require(all((g[i]>>j&1)==(g[j]>>i&1) for i,j in combinations(range(n),2)))
        graphs.append(g)
    require(len(graphs)==24)
    return graphs
def audit(g):
    d=[z.bit_count() for z in g]
    require(set(d).issubset({10,11}))
    v=range(21)
    t=Counter()
    for a in combinations(v,3):
        if all(g[i]>>j&1 for i,j in combinations(a,2)):t.update(a)
    require(min(t[i] for i in v)>=18)
    for a in combinations(v,4):require(any(not(g[i]>>j&1) for i,j in combinations(a,2)))
    for a in combinations(v,5):require(any(g[i]>>j&1 for i,j in combinations(a,2)))
    return sum(d)//2,sum(t.values())//3
def same(g,h):
    def colors(r):
        return [(x.bit_count(),tuple(sorted((r[j]&x).bit_count() for j in range(21) if x>>j&1))) for x in r]
    a,b=colors(g),colors(h)
    if sorted(a)!=sorted(b):return False
    def place(q,rem):
        if not rem:return True
        options={i:[j for j in range(21) if j not in q.values() and a[i]==b[j] and all(
            (g[i]>>u&1)==(h[j]>>v&1) for u,v in q.items())] for i in rem}
        k=min(rem,key=lambda i:len(options[i]))
        for j in options[k]:
            if place({**q,k:j},rem-{k}):return True
        return False
    return place({},set(range(21)))
def g6(g):
    # Order followed by upper triangle in column-major order.
    bits=''.join(str(g[i]>>j&1) for j in range(21) for i in range(j))
    return chr(63+21)+''.join(chr(63+int(bits[k:k+6],2)) for k in range(0,len(bits),6))
a=load('discovery18.txt')
b=load('local18.txt')
seen=set()
for i,g in enumerate(a):
    matches=[j for j,h in enumerate(b) if same(g,h)]
    require(len(matches)==1 and matches[0] not in seen)
    seen.add(matches[0])
    print('catalogue',i,'checked representative',matches[0],'edges, triangles',audit(g))
s=''.join(g6(g)+'\n' for g in a)
if '--write' in sys.argv:open('low21.g6','wb').write(s.encode())
require(open('low21.g6','rb').read()==s.encode())
print('VERIFIED 24 representatives and order-preserving graph6 export')
