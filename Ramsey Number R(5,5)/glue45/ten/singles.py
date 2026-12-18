"""Independent labelled census of the graph of singles in cycles.tex."""
from itertools import combinations,permutations,product

def need(ok,reason):
    if not ok:raise ArithmeticError(reason)
def vectors(n,d):
    if d>=0:
        for group in combinations(range(n),d):yield sum(1<<i for i in group)
def hgraphs(k):
    # k high-degree groups of each sign. Each induced graph has even degrees.
    inner=[]
    for m in range(1<<(k*(k-1)//2)):
        a=[0]*k
        for bit,(i,j) in enumerate(combinations(range(k),2)):
            if m>>bit&1:a[i]|=1<<j;a[j]|=1<<i
        if all(bin(x).count('1')%2==0 for x in a):inner.append(a)
    for a,b in product(inner,repeat=2):
        r=[5-x.bit_count() for x in a]
        c=[5-x.bit_count() for x in b]
        if sum(r)!=sum(c) or max(r+c)>k:continue
        rows=[];cols=[0]*k
        def visit(j):
            if j==k:
                g=[x+(y<<k) for x,y in zip(a,rows)]+[y+(x<<k) for x,y in zip(b,cols)]
                if all(((g[i]&g[j]).bit_count()&1)==(int(i//k==j//k)&(g[i]>>j))
                       for i,j in combinations(range(2*k),2)):
                    yield tuple(g)
                return
            for mask in vectors(k,r[j]):
                if any(not 0<=c[t]-((mask>>t)&1)<=k-1-j for t in range(k)):continue
                if any((((a[j]&a[t]).bit_count()+(mask&rows[t]).bit_count())&1)!=((a[j]>>t)&1)
                       for t in range(j)):continue
                rows.append(mask)
                for t in range(k):
                    if mask>>t&1:cols[t]|=1<<j;c[t]-=1
                yield from visit(j+1)
                for t in range(k):
                    if mask>>t&1:cols[t]^=1<<j;c[t]+=1
                rows.pop()
        yield from visit(0)

def check_single():
    for k in (3,4,5):
        found=set(hgraphs(k));print('single degree-five part',2*k,'sign-labelled',len(found))
        target=set()
        if k==5:
            F=31
            for p in permutations(range(k)):
                inv=[p.index(i) for i in range(5)]
                target.add(tuple([F^(1<<i)^(1<<(5+p[i])) for i in range(5)]+
                                 [(F<<5)^(1<<(i+5))^(1<<inv[i]) for i in range(5)]))
        need(found==target,'unresolved single graph')

if __name__=='__main__':
    check_single()
    print('VERIFIED graph of singles')
