"""Independent check for the one-colour extension theorem.
No imports from the other project scripts, no isomorphism reduction.
"""
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from collections import Counter
from functools import lru_cache
if not __debug__:raise RuntimeError("Enable Python assertions")

def types(S):return list(combinations_with_replacement(S,3))
def links(mark):
    # 'j' is the exceptional colour. Every possible clone has one state
    # L for ccj, O for cjj, H for neither. With strict curvature there
    # is at most one of each. H must be the hub if present.
    groups=[];tail=[];slots={}
    for k,row in enumerate(mark):
        g=[]
        for letter in row:
            slots[len(tail)]=letter;g.append(len(tail));tail.append(k)
        groups.append(g)
    j=len(tail)
    V=list(range(j+1))
    fixed=set()
    for x in types(V):
        a,b,c=x
        if c<j:
            r=[tail[l] for l in x]
            if len(set(r))==3 or any(r.count(i)==2 and (i+1)%3 in r for i in range(3)):fixed.add(x)
        elif b==j:
            if a<j and slots[a]=='O':fixed.add(x)
        elif a==b:
            if slots[a]=='L':fixed.add(x)
        elif tail[a]==tail[b]:fixed.add(x)
    menus=[]
    for i,g in enumerate(groups):
        h=next((u for u in g if slots[u]=='H'),None)
        menu=[] if h is not None else [set()]
        if h is None:h=next((u for u in g if slots[u]=='O'),None)
        if h is not None:
            nxt=groups[(i+1)%3]
            for l in range(1,len(nxt)+1):
                for neigh in combinations(nxt,l):
                    menu.append({tuple(sorted((h,v,j))) for v in neigh})
        menus.append(menu)
    forbidden=list(set(combinations(q,3)) for q in combinations_with_replacement(V,4) if q[-1]==j)
    add=set(t for t in types(V) if t[-1]==j)
    for choice in product(*menus):
        e=fixed.union(*choice)
        if any(q<=e for q in forbidden):continue
        blocked=set()
        for q in forbidden:
            d=q-e
            if len(d)==1:blocked.update(d)
        if add-e-blocked:continue
        yield tuple(groups),e,j

def witnesses(groups,e,j):
    n=j+1
    def accepted(*t):return int(tuple(sorted(t)) in e)
    # Clip the full positive orthant successively by all the within-group
    # stationarity equations. Seek strict positive support after every clip.
    V=range(n)
    rays={tuple(int(u==v) for v in V) for u in V}
    for g in groups:
        for i,k in zip(g,g[1:]):
            L=[(1 if v==j else 2)*(accepted(i,j,v)-accepted(k,j,v)) for v in V]
            side=[(x,sum(a*b for a,b in zip(x,L))) for x in rays]
            rays={x for x,s in side if s==0}
            for x,a in side:
                if a<=0:continue
                for y,b in side:
                    if b>=0:continue
                    v=tuple(a*t-b*s for s,t in zip(x,y))
                    p=gcd(*v)
                    rays.add(tuple(l//p for l in v))
            if not all(any(x[k] for x in rays) for k in V):return None
    return tuple(sorted(rays))
def independent_test(n,e,rays):
    V=range(n)
    val=[[[5-9*int(tuple(sorted((i,k,l))) in e) for l in V] for k in V] for i in V]
    @lru_cache(None)
    def score(x,y):
        return tuple(sum(a*b*val[i][k][l] for k,a in enumerate(x) for l,b in enumerate(y) if a and b) for i in V)
    @lru_cache(None)
    def curv(x):
        return tuple(sum(x[l]*(val[i][i][l]+val[k][k][l]-2*val[i][k][l]) for l in V) for i,k in combinations(V,2))
    @lru_cache(None)
    def gap(x,y):
        a=sum(x);b=sum(y)
        return sum(abs(u*b*b-2*v*a*b+w*a*a) for u,v,w in zip(score(x,x),score(x,y),score(y,y)))/(a*b)**2
    def spans(q):return all(any(x[i] for x in q) for i in V)
    count=Counter()
    def recur(q,depth):
        count['nodes']+=1
        if depth>=70 or count['nodes']>200000:raise ValueError('unresolved cone')
        if not spans(q):
            count['face']+=1;return
        if any(max(h)<=0 for h in zip(*(curv(x) for x in q))):
            count['flat']+=1;return
        cross=[score(x,y) for x,y in combinations_with_replacement(q,2)]
        candidates=[i for i in V if all(u[i]>=0 for u in cross)]
        surviving=[x for x in q if all(score(x,x)[i]==0 for i in candidates)]
        if not spans(surviving):
            count['station']+=1;return
        for i,k in product(V,V):
            if i!=k and all(u[i]>=u[k] for u in cross):
                surviving=[x for x in surviving if score(x,x)[i]==score(x,x)[k]]
                if not spans(surviving):
                    count['difference']+=1;return
        if len(surviving)<len(q):
            count['reduced']+=1;recur(surviving,depth+1);return
        left,right=max(combinations(q,2),key=lambda xy:gap(*xy))
        v=tuple(a+b for a,b in zip(left,right))
        for gone in (left,right):
            child=[x for x in q if x!=gone]+[v]
            recur(child,depth+1)
    recur(list(rays),0)
    return count
def main():
    classes=[x for k in range(4) for x in combinations('OLH',k)]
    total=Counter();count=Counter()
    for m in product(classes,repeat=3):
        if sum(map(len,m))<3:continue
        for groups,e,j in links(m):
            count[j+1,'maximal']+=1
            r=witnesses(groups,e,j)
            if r is None:continue
            count[j+1,'feasible']+=1
            total.update(independent_test(j+1,e,r))
    print(sorted(count.items()))
    print(total)
if __name__=='__main__':main()
