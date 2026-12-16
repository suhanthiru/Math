"""Check the Petersen-minus-a-vertex construction for Question 3.8.

The infinite-family argument is in the paper. This program enumerates the
local possibilities, checks the counting obstruction and exercises the
positive coloring and conversion algorithms on explicit bridgeless examples.
"""
from collections import Counter, deque
from itertools import combinations
from construct import construct
from verify_construct import identify, validate

# Exactly the cyclic order and colors in the manuscript. The fourth color
# is encoded as 3. At each of vertices 6,7,8 the external edge has color 0.
RIM = [(i, (i+1) % 6) for i in range(6)]
LEGS = [(i, 6+i % 3) for i in range(6)]
BLOCK = RIM + LEGS
COLORS = '010203' + '222111'


def ordinary(i, masks):
    if i == len(BLOCK):
        return 1
    u,v = BLOCK[i]
    total = 0
    for t in (1,2,4):
        if (masks[u] | masks[v]) & t == 0:
            masks[u] ^= t
            masks[v] ^= t
            total += ordinary(i+1, masks)
            masks[u] ^= t
            masks[v] ^= t
    return total


def distance(n, es, sources):
    d = [n]*n
    queue = deque(sources)
    for v in sources:
        d[v]=0
    adj = [[] for _ in range(n)]
    for u,v in es:
        adj[u].append(v)
        adj[v].append(u)
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if d[v] == n:
                queue.append(v)
                d[v] = d[u]+1
    return d


def local():
    assert identify(10, [tuple(sorted(e)) for e in BLOCK]+[(j,9) for j in range(6,9)])=='petersen'
    assert ordinary(0,[0]*9)==0
    hist=Counter(tuple(sorted(distance(9,BLOCK,e)[6:])) for e in BLOCK)
    assert hist=={(0,2,2):6,(1,1,2):6}
    # Each block contributes 4. For distance five each of the 3t/2
    # links would need at least 3, giving a contradiction.
    for h in hist:
        assert sum(h)==4
    # All internal edges are on cycles, even before substitution.
    for e in BLOCK:
        assert max(distance(9, [a for a in BLOCK if a!=e], [0]))<9
    print('Block identified, no ordinary 3-coloring. Port distances',sorted(hist.items()))


def example(t, links, successor=None):
    assert t>=2 and 2*len(links)==3*t
    # Incidence multiplicities are allowed for the two-vertex base.
    # No loop or parallel edge occurs in the resulting graph.
    edges = {}
    ends = [6]*t
    far = [7]*t
    def add(u,v,c):
        e = min(u,v),max(u,v)
        assert u!=v and e not in edges
        edges[e]=c
    for j,(x,y) in enumerate(links):
        assert x!=y
        assert max(distance(t, links[:j]+links[j+1:], [0]))<t
        if successor is not None:
            if successor(x)==y:
                far[x]=ends[x]
                assert successor(y)!=x
            if successor(y)==x:
                far[y]=ends[y]
        add(9*x+ends[x],9*y+ends[y],'0')
        ends[x]+=1
        ends[y]+=1
    assert ends==[9]*t
    for i in range(t):
        # In the printed pattern the port far from the star is 7.
        def turn(v):
            shift=far[i]-7
            return 9*i+((v+shift)%6 if v<6 else 6+(v+shift)%3)
        for (a,b),c in zip(BLOCK,COLORS,strict=True):
            add(turn(a),turn(b),c)
    n=9*t
    es=sorted(edges)
    word=''.join(edges[e] for e in es)
    assert validate(n,es,word)==t
    # Run from scratch and with an optimal partial coloring.
    k=validate(n,es,construct(n,es))
    assert k>=t
    assert validate(n,es,construct(n,es,word),t)==t
    selected=[e for e in es if edges[e]=='3']
    tight = 0
    for i,e in enumerate(selected):
        d=distance(n,es,e)
        tight+=sum(min(d[u],d[v])==3 for u,v in selected[i+1:])
    assert tight*2==t
    print('order',n,'resistance',t,'from scratch',k,'tight pairs in explicit coloring',tight)


def check():
    local()
    example(2,[(0,1)]*3)
    example(4,list(combinations(range(4),2)),lambda x: (x+1)%4)
    for m in (3,4,5,9,16,33):
        links=[(u+i,u+(i+1)%m) for u in (0,m) for i in range(m)]
        example(2*m,links+[(i,i+m) for i in range(m)],lambda x: (x//m)*m+(x+1)%m)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    check()
