"""Independent P17 contact audit. Build forbidden-event bitsets by point
incidence, then intersect full domains. Standard-library Python only."""
from itertools import combinations,permutations
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys,time
from fours import paley,masks
from minimal import adj,sub
from array import array
labels={}
def key(n,w):
    if n not in labels:labels[n]=array('i',[-1])*(1<<(n*(n-1)//2))
    cache=labels[n]
    if cache[w]==-1:
        images={sub(w,q) for q in permutations(range(n))}
        smallest=min(images)
        for j in images:cache[j]=smallest
    return cache[w]
from collect import matrix,g6

def need(test,why):
    if not test:raise ValueError(why)
def joined(g,v):
    return all(g[i]>>j&1 for i,j in combinations(v,2))
def avoids(g):
    n=len(g)
    h=[x^((1<<n)-1)^(1<<i) for i,x in enumerate(g)]
    return all(not joined(g,v) for v in combinations(range(n),4)) and all(
        not joined(h,v) for v in combinations(range(n),5))
def subsets(g,k):
    return [sum(1<<i for i in v) for v in combinations(range(len(g)),k) if joined(g,v)]
B=paley()
A=(1<<17)-1
R=[x^A^(1<<i) for i,x in enumerate(B)]
def prepare():
    global rows,limit,present,allow,must,permitted
    tr=subsets(B,3)
    rows=[i for i in range(1<<17) if not any(i&q==q for q in tr)]
    need(len(rows)==7991,'Paley contact catalogue')
    m=len(rows)
    limit=(1<<m)-1
    present=[sum(1<<k for k,r in enumerate(rows) if r>>i&1) for i in range(17)]
    allow=[[],[]]
    must=0
    red_triples=subsets(R,3)
    red=[(x,hit(x)) for x in red_triples]
    blue=[(x,limit^contain(x)) for x in subsets(B,2)]
    for i,x in enumerate(rows):
        a=b=limit
        for q,s in red:
            if not x&q:a&=s
        for q,s in blue:
            if x&q==q:b&=s
        if any(a&p==a for p in present):must|=1<<i
        allow[1].append(a)
        allow[0].append(b)
    # Arbitrary red neighbours in P and in the new graph together number at most 17.
    permitted=[sum(1<<k for k,r in enumerate(rows) if r.bit_count()>=d) for d in range(7)]
    print('setup',m,'contacts, mandatory centre rows',must.bit_count(),flush=True)

def hit(s):
    a=0
    for i in masks(s):a|=present[i]
    return a
def contain(s):
    a=limit
    for i in masks(s):a&=present[i]
    return a
@lru_cache(None)
def triangle(c,t):
    if c==0:return limit^hit(t)
    a=limit
    for i,j in combinations(masks(t),2):
        if R[i]>>j&1:a&=present[i]|present[j]
    return a

def exclude(n,w):
    starts=[]
    print('testing',n,w,flush=True)
    for i in range(n):
        neigh=[j for j in range(n) if adj(w,i,j)]
        d=permitted[len(neigh)]
        if any(all(not adj(w,j,k) for j,k in combinations(v,2)) for v in combinations(neigh,3)):
            d&=~must
        starts.append(d)
    # Use only cyclic translations (the Rust audit uses the larger square-affine group).
    a=0
    for j,x in enumerate(rows):
        if all(((x<<k)&A | (x>>(17-k)))>=x for k in range(1,17)):a|=1<<j
    degree=[sum(adj(w,i,j) for j in range(n)) for i in range(n)]
    starts[max(range(n),key=lambda i:(degree[i],i))]&=a
    stats=Counter()
    def dfs(d,q):
        stats[len(q)]+=1
        if not d:raise ValueError(('extension found',n,w,q))
        i=min(d,key=lambda k:(d[k].bit_count(),-degree[k]))
        for ix in masks(d[i]):
            x=rows[ix]
            child={}
            for j,opt in d.items():
                if j==i:continue
                c=adj(w,i,j)
                z=opt&allow[int(c)][ix]
                if not z:break
                for k,y in q.items():
                    if adj(w,i,k)==c==adj(w,j,k):
                        z&=triangle(c,(A^(x|y)) if c else x&y)
                if not z:break
                child[j]=z
            else:dfs(child,{**q,i:x})
    start=time.perf_counter()
    dfs(dict(enumerate(starts)),{})
    print('excluded',n,w,'states',sum(stats.values()),round(time.perf_counter()-start,3),flush=True)
def audit():
    pack=Path('all.cert').read_text().splitlines()
    exports=iter(Path('all.g6').read_text().splitlines())
    yes=set();no=set()
    for row in pack:
        c,*r=row.split();n,w,*q=map(int,r)
        need(1<=n<=7 and key(n,w)==w,'word')
        if c=='Y':
            need(len(q)==n and all(0<=x<=A for x in q),'rows')
            g=matrix(n,w,q);need(avoids(g),'invalid witness')
            need(next(exports)==g6(g),'graph6 export')
            need((n,w) not in yes,'duplicate witness')
            yes.add((n,w))
        else:
            need(c=='N' and not q and (n,w) not in no,'obstruction')
            no.add((n,w))
    need(next(exports,None) is None,'extra graph')
    # Generate by one-vertex extension, then compare classes directly.
    previous={0};accepted=set();rejected=set()
    for n in range(1,8):
        current=set()
        for h in previous:
            for tail in range(1<<(n-1)):
                w=h+(tail<<((n-1)*(n-2)//2))
                if any(all(adj(w,i,j) for i,j in combinations(v,2)) for v in combinations(range(n),5)):continue
                if any(all(not adj(w,i,j) for i,j in combinations(v,2)) for v in combinations(range(n),4)):continue
                current.add(key(n,w))
        previous=current
        for w in current:
            contains=any((m,key(m,sub(w,u))) in no for m in range(4,n+1) for u in combinations(range(n),m))
            need(((n,w) in yes)!=contains,('coverage',n,w))
            if not contains:accepted.add((n,w))
            if (n,w) in no:rejected.add((n,w))
        print('order',n,'classes',len(current),'extendable',sum(i==n for i,w in accepted),flush=True)
    need(accepted==yes and rejected==no,'mismatched word list')
    prepare()
    for n,w in sorted(no):exclude(n,w)
    print('VERIFIED Paley extensions by translation symmetry and arbitrary-precision bitsets')
if __name__=='__main__':audit()
