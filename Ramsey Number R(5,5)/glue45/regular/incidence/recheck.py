"""Second integer replay with degree-first generation and no external files."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache

def require(p):
    if not p:
        raise ArithmeticError('local inequality failed')

# Entries are for degree pairs 22,23,24,33,34,44 then multiplicities 0,1,2.
WEIGHTS = [
    ((28,28,3,6,0,0), (0,2,7)),
    ((52,42,8,14,4,0), (12,7,14)),
    ((416,320,82,124,41,0), (123,75,111))
]
TYPES = tuple(combinations_with_replacement((2,3,4),2))

def value(pairs, witnesses, k):
    f,q=WEIGHTS[k]
    return sum(a*pairs[b] for a,b in zip(f,TYPES))-sum(a*witnesses[j] for j,a in enumerate(q))

def ten(d):
    # Keep the least upper-triangle word for some degree-preserving
    # labelling by requiring an ordered prefix in each tied cell.
    g=[0]*10
    def dfs(i):
        if i==10:
            yield tuple(g)
            return
        need=d[i]-g[i].bit_count()
        unseen=range(i+1,10)
        poss=[j for j in unseen if g[j].bit_count()<d[j] and not g[j]&g[i]]
        if need<0 or len(poss)<need:return
        for contacts in combinations(poss,need):
            if any(j<9 and d[j]==d[j+1] and g[j]==g[j+1] and j+1 not in contacts for j in contacts):continue
            for j in contacts:g[i]|=1<<j;g[j]|=1<<i
            if all(g[j].bit_count()+8-i>=d[j] for j in unseen):
                yield from dfs(i+1)
            for j in contacts:g[i]^=1<<j;g[j]^=1<<i
    yield from dfs(0)

def check_edges():
    hist=Counter()
    tests=0
    for d in combinations_with_replacement((2,3,4),10):
        if sum(d)%2:continue
        m=sum(d)//2
        if m<15 or (m==15 and max(d)>3):continue
        if d.count(2)>2:continue
        for g in ten(d):
            tests+=1
            marks=Counter()
            for i,j,k,l in combinations(range(10),4):
                if g[i]>>j&1 or (g[i]|g[j])>>k&1 or (g[i]|g[j]|g[k])>>l&1:continue
                if (g[i]|g[j]|g[k]|g[l]).bit_count()<6:break
                marks[(g[i]&g[j]&g[k]&g[l]).bit_count()]+=1
            else:
                hist[m]+=1
                pairs=Counter((d[i],d[j]) for i,j in combinations(range(10),2) if g[i]>>j&1)
                if m>=18:
                    x=value(pairs,marks,0)
                    require(x<=0)
                    if not x:
                        require(m==18 and min(d)==3 and max(d)==4 and marks[2]==2)
                require(value(pairs,marks,1)+44*m<=810)
                require(value(pairs,marks,2)+180*d.count(4)<=1245)
    print('degree-ordered leaves',tests,'surviving multiplicities',dict(sorted(hist.items())),flush=True)
    require(all(hist[m] for m in range(15,21)))

@lru_cache(None)
def opposed(n):
    rows=set();V=range(n);edges=list(combinations(V,2))
    sets4=list(combinations(V,4));sets5=list(combinations(V,5))
    for y in product((False,True),repeat=len(edges)):
        g=[set() for _ in V]
        for flag,(i,j) in zip(y,edges):
            if flag:g[i].add(j);g[j].add(i)
        if any(all(j in g[i] for i,j in combinations(s,2)) for s in sets4):continue
        if any(all(j not in g[i] for i,j in combinations(s,2)) for s in sets5):continue
        h=Counter(len(g[i]&g[j]) for i,j in edges if j in g[i])
        rows.add(tuple(h[k] for k in range(3)))
    return rows

def check_fours():
    total=0
    for t in combinations_with_replacement((2,3,4),4):
        if any(sum(t)-a<8 for a in t):continue
        p=Counter(combinations(t,2))
        for h in opposed(17-sum(t)):
            total+=1
            for k in range(3):
                x=value(p,h,k)
                require(x>=0)
                if not x and k==0 and min(t)>=3:require(h[2]%4==0)
    require(total>0 and 2*495%4!=0)
    print('four profiles after grouping',total,flush=True)

if __name__=='__main__':
    check_fours()
    check_edges()
    print('VERIFIED minimum at most 17, fours at most',810*990//264,
          'and saturated triangles at most',1245*990//540)
