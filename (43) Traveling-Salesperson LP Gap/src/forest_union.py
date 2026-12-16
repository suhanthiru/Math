"""Exact connector packing by augmenting paths in a union of graphic matroids.

All node numbers in 0..n-1. Repeated entries of the list of spanning
subgraphs are separate demands. Edge copies start unused in all forests.
In each forest its fixed edges are free and contracted. A physical copy
can be used as a connector at most once over the whole list.
"""
from collections import deque,Counter
from itertools import combinations
import json

def require(x,*msg):
    if not x:raise ValueError(msg)

def connect(n,edges,free,capacity=1):
    """Return directed-use-free double masks, or (None, obstruction).
    The obstruction is a set B of free physical edges violating the rank bound.
    """
    m=len(edges)
    room=([capacity]*m if isinstance(capacity,int) else list(capacity))
    require(all(type(x) is int and x>=0 for x in room) and len(room)==m)
    # A row represents the contracted vertices by block labels, with one
    # connector tree on top. All copies of a physical edge are equivalent.
    base=[]
    for f in free:
        c=list(range(n))
        for i,(u,v) in enumerate(edges):
            if f>>i&1 and c[u]!=c[v]:
                a,b=c[u],c[v]
                c=[a if z==b else z for z in c]
        base.append([(c[u],c[v]) for u,v in edges])
    trees=[set() for _ in free]
    need=[len(set(x for pair in b for x in pair))-1 for b in base]
    require(len(set(x for uv in edges for x in uv))==n)
    target=sum(need)
    # For each row compute current fundamental circuits. A missing value
    # denotes an improving edge. A zero bitset denotes a loop.
    reach=[None]*len(base)
    def refresh(r):
        c=list(range(n));path=[0]*n
        for e in trees[r]:
            u,v=base[r][e];a,b=c[u],c[v]
            require(a!=b,'cycle')
            t=path[u]^path[v]^(1<<e)
            for j in range(n):
                if c[j]==b:
                    path[j]^=t;c[j]=a
        reach[r]=[None if c[u]!=c[v] else path[u]^path[v] for u,v in base[r]]
    for r in range(len(base)):refresh(r)
    def assign(e,r):
        require(e not in trees[r])
        trees[r].add(e)
    for step in range(target):
        prev={e:None for e in range(m) if room[e]}
        q=deque(prev)
        dest=None
        while q and dest is None:
            x=q.popleft()
            for j,h in enumerate(reach):
                use=h[x]
                if use is None:dest=x,j;break
                while use:
                    u=use&-use;use-=u
                    e=u.bit_length()-1
                    if e not in prev:
                        prev[e]=(x,j);q.append(e)
        if dest is None:
            B=sum(1<<e for e in prev)
            # Direct independent numerical obstruction.
            def count(g):
                C=[1<<j for j in range(n)]
                for i,(u,v) in enumerate(edges):
                    if g>>i&1:
                        a,b=C[u],C[v]
                        C=[a|b if z in (a,b) else z for z in C]
                return len(set(C))
            left=sum(count(f|B)-1 for f in free)
            right=sum((capacity if isinstance(capacity,int) else capacity[i])
                      for i in range(m) if not B>>i&1)
            require(left>right,'failed augmenting search',left,right)
            return None,(B,left,right)
        v,r=dest
        change=[(None,v,r)]
        while prev[v] is not None:
            u,r=prev[v]; change.append((v,u,r));v=u
        room[v]-=1
        for x,y,r in change:
            if x is not None:trees[r].remove(x)
        for x,y,r in change:assign(y,r)
        for r in {z[2] for z in change}:refresh(r)
    require(all(len(t)==k for t,k in zip(trees,need)))
    return [sum(1<<e for e in t) for t in trees],None

def naive_check(n,E,free,doubles,cap=1):
    """Explicit labelled graph search and physical edge capacity check."""
    require(len(free)==len(doubles))
    used=Counter()
    for s,t in zip(free,doubles):
        require(0<=s<1<<len(E) and 0<=t<1<<len(E) and not s&t)
        G=[[] for _ in range(n)]
        for i,(a,b) in enumerate(E):
            if t>>i&1:used[i]+=1
            if (s|t)>>i&1:G[a].append(b);G[b].append(a)
        stack=[0];vs={0}
        for u in stack:
            for v in G[u]:
                if v not in vs:vs.add(v);stack.append(v)
        require(len(vs)==n,'disconnected')
    for i,k in used.items():require(k<=(cap if type(cap) is int else cap[i]),'capacity')

def trials(count=450):
    import random
    rng=random.Random(198063)
    ok=0
    for j in range(count):
        n=rng.randint(3,8);E=list(combinations(range(n),2))
        times=rng.randint(2,10)
        free=[rng.getrandbits(len(E))&rng.getrandbits(len(E)) for k in range(times)]
        cap=[rng.randint(0,2) for _ in E]
        J,O=connect(n,E,free,cap)
        if J is not None:
            naive_check(n,E,free,J,cap);ok+=1
        else:require(O[1]>O[2])
    print('FOREST_OK feasible',ok,'exact violating sets',count-ok)
if __name__=='__main__':trials()
