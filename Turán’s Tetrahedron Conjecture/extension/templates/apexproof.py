"""Check all larger apex extensions after the exact reduction in apex.py."""
from apex import *
from math import gcd,lcm
from functools import cache
def det(a):
    if not a:return 1
    return sum((1-2*(j%2))*v*det([r[:j]+r[j+1:] for r in a[1:]]) for j,v in enumerate(a[0]))
def integer(a):
    d=lcm(*(u.denominator for u in a))
    b=[int(u*d) for u in a]
    g=gcd(*b)
    return tuple(x//g for x in b) if g else tuple(b)
def extreme(X):
    m=len(X[0]);n=len(X)
    rays=set()
    for rows in combinations(X,m-1):
        t=[(1-2*(j%2))*det([r[:j]+r[j+1:] for r in rows]) for j in range(m)]
        q=integer([sum(u*v for u,v in zip(r,t)) for r in X])
        if max(q)==0:q=tuple(-a for a in q)
        if min(q)>=0 and max(q)>0:rays.add(q)
    assert all(any(r[i] for r in rays) for i in range(n))
    return sorted(rays)
def check(X,T):
    rays=extreme(X)
    n=len(X);V=range(n)
    pairs=list(combinations(V,2))
    D=[[[5-9*T[i,j,k] for k in V] for j in V] for i in V]
    @cache
    def form(r,s):return tuple(sum(D[i][j][k]*u*v for j,u in enumerate(r) if u for k,v in enumerate(s) if v) for i in V)
    @cache
    def curvature(r):
        return sum((sum(a*(2*T[i,j,k]-T[i,i,k]-T[j,j,k]) for k,a in enumerate(r))>0)<<h for h,(i,j) in enumerate(pairs))
    @cache
    def support(r):return sum((v>0)<<i for i,v in enumerate(r))
    def union(pool):
        v=0
        for x in pool:v|=x
        return v
    def dot(u,v):return sum(a*b for a,b in zip(u,v))
    @cache
    def metric(a,b):
        c=sum(a);d=sum(b)
        return sum(abs(u/c**2+v/d**2-2*w/c/d) for u,v,w in zip(form(a,a),form(b,b),form(a,b)))
    counts=Counter()
    def node(q,depth):
        counts['nodes']+=1
        counts['depth']=max(counts['depth'],depth)
        if depth>64 or counts['nodes']>100000:raise ValueError(q)
        if union(map(support,q))!=2**n-1:
            counts['boundary']+=1;return
        if union(map(curvature,q))!=2**len(pairs)-1:
            counts['curv']+=1;return
        data=[form(a,b) for a,b in unordered(q,2)]
        for i in V:
            if all(v[i]>=0 for v in data) and union(support(a) for a in q if form(a,a)[i]==0)!=2**n-1:
                counts['degree']+=1;return
        for i,j in pairs:
            for s in [1,-1]:
                if all(s*(v[i]-v[j])>=0 for v in data) and union(support(a) for a in q if form(a,a)[i]==form(a,a)[j])!=2**n-1:
                    counts['difference']+=1;return
        for a in q:
            if all(dot(a,v)>=0 for v in data) and union(support(b) for b in q if dot(a,form(b,b))==0)!=2**n-1:
                counts['mixed']+=1;return
        a,b=max(combinations(q,2),key=lambda p:metric(*p))
        c=tuple(x+y for x,y in zip(a,b))
        for u in [a,b]:node(tuple(c if v==u else v for v in q),depth+1)
    if len(rays)<=len(X[0]):node(tuple(rays),0)
    else:
        for q in combinations(rays,len(X[0])):node(q,0)
    return len(rays),counts
if __name__=='__main__':
    import sys
    stats=Counter();dep=0;m=0
    for i,(c,X,T) in enumerate(enumerate_apex(int(sys.argv[1]) if len(sys.argv)>1 else 7)):
        rays,count=check(X,T)
        dep=max(dep,count.pop('depth',0));m=max(rays,m)
        stats.update(count)
        print(i,len(X),rays,count['nodes'],flush=True)
    print('maximum depth',dep,'maximum rays',m,stats)
