"""Exact block rounding on binary tight hierarchies with denominator q.

For qx integral there are q blocks of three rows. Each individual label
must get four copies in total. This file treats the case where the block
rule works at all branches. A particular choice of blocks can also work
outside the sufficient entry test (P). Failure of a trial is not a gap.
"""
from collections import Counter,defaultdict
from itertools import product
from functools import reduce
from operator import xor
from third_round import Piece,hierarchy,require


class Blocking(Exception):
    """The particular triple layout does not have a two-cell extension."""


def allocate(req, supply, rng=None):
    """Place two cells in each block.  Cell index 2*a+b.
    req consists of pairs (row, column) with None for no preference.
    Index 1 must be the less frequent on either side.
    """
    n = len(req)
    a,b,c,d = supply
    x,y = c+d,b+d
    require(a+b+c+d==2*n and max(x,y)<=n and min(supply)>=0,'supplies')
    R = sum(r==1 for r,s in req)
    C = sum(s==1 for r,s in req)
    F = req.count((1,1))
    require(R<=x and C<=y,'marginal requests')
    if R+C-F>x+y-d:raise Blocking((req,supply))
    low = max(d, x+y-n, F)
    high = min(x,y,x+y-R-C+F)
    require(low<=high,'overlap interval')
    t = low if rng is None else rng.randint(low,high)
    pairs = [(3,0)]*d + [(2,1)]*(t-d)
    if rng:rng.shuffle(pairs)
    rem = [[(j,0)]*v for j,v in [(0,n-x-y+t),(1,y-t),(2,x-t)]]+[pairs]
    out = [None]*n
    order = list(range(n))
    if rng:rng.shuffle(order)
    order.sort(key=lambda i: -sum(v==1 for v in req[i]))
    for i in order:
        r,s = req[i]
        j = 2*(r==1)+(s==1)
        if not j: j=next(h for h in range(4) if rem[h])
        if not rem[j]: j=3
        out[i]=rem[j].pop()
        u,v=out[i]
        require((r is None or r in (u//2,v//2)) and
                (s is None or s in (u%2,v%2)), 'unmet request')
    require(not any(rem),'cell mass')
    return out


def color(row,labels):
    return reduce(xor,(row[0].get(e,0) for e in labels),0)


def token(row, label, bits, double=0):
    require(bits in (0,3,5,6) and not (bits&double) and double in (0,1,2,4),'colors')
    require(label not in row[0],'label assigned twice in block')
    row[0][label] = bits
    if double:row[1][label]=double


def split(K,E,child):
    """Return labels in cell group 1 on K and in the opposite group on E."""
    if child is None:return set(),set()
    a,b = map(set,child.bundles[:2])
    require(set(K)|set(E)==a|b and not a&b,'hierarchy consistency')
    if len(a.intersection(K))>len(b.intersection(K)):a,b=b,a
    return a.intersection(K),b.intersection(E)


def info(nodes,i):
    L,R,K = nodes[i].bundles
    _,right,left = nodes[i].children
    A,I = split(K,L,None if left is None else nodes[left])
    B,J = split(K,R,None if right is None else nodes[right])
    cells = [[] for _ in range(4)]
    for e in K:cells[2*(e in A)+(e in B)].append(e)
    return I,J,cells


def passes(cells):
    a,b,c,d = map(len,cells)
    return a <= b+c+d or d==0


def ask(i,T):
    return 0 if i==0 else 1 if i==T else None


def extend(rows,L,R,K,details,rng,stats):
    I,J,cells = details
    state = []
    req = []
    for row in rows:
        T = color(row,L)
        i,j = color(row,I),color(row,J)
        require(T and T==color(row,R),'nonzero input')
        state.append((T,i,j))
        req.append((ask(i,T),ask(j,T)))
    local = [[v for e in cell for v in (e,e)] for cell in cells]
    if rng:
        for pool in local:rng.shuffle(pool)
    assigned = allocate(req,list(map(len,local)),rng)
    for row,(T,i,j),(r,s),(a,b) in zip(rows,state,req,assigned):
        def meets(k):
            return (r is None or r==k//2) and (s is None or s==k%2)
        if meets(b) and (not meets(a) or rng and rng.randrange(2)):a,b=b,a
        e,f = local[a].pop(),local[b].pop()
        if meets(a):
            if e==f:token(row,e,T,7^T)
            else:
                token(row,e,T)
                token(row,f,0,7^T)
            stats['one'] += 1
        else:
            require(r is not None and s is not None and e!=f,'two requests')
            u,v = [z for z in (3,5,6) if z!=T]
            if rng and rng.randrange(2):u,v=v,u
            token(row,e,u)
            token(row,f,v)
            stats['two'] += 1
        require(color(row,K)==T,'triangle total')
        X=color(row,cells[2]+cells[3]);Y=color(row,cells[1]+cells[3])
        require(T^i^X and T^j^Y,'child totals')
    require(not any(local),'unused label')


def reroot(nodes,r):
    """Build a children-first ordering with the old triangle r at the root."""
    adj=[list(p.children) for p in nodes]
    for i,p in enumerate(nodes):
        for j in p.children:
            if j is not None:
                require(adj[j][0] is None,'input orientation')
                adj[j][0]=i
    seq=[(r,None)]
    for i,parent in seq:
        for j in adj[i]:
            if j not in (None,parent):seq.append((j,i))
    order={i:k for k,(i,parent) in enumerate(reversed(seq))}
    out=[]
    for i,parent in reversed(seq):
        j=adj[i].index(parent) if parent is not None else 0
        inds=[(j+h)%3 for h in range(3)]
        bundles=tuple(nodes[i].bundles[k] for k in inds)
        kids=tuple(order.get(adj[i][k]) if k!=j or parent is None else None for k in inds)
        out.append(Piece(bundles,kids))
    require(len(out)==len(nodes),'tree order')
    return out


def initialize(nodes,q,rng=None):
    """Decompose a circulation, one block per unit of flow through a layer."""
    P=nodes[-1]
    nexts=defaultdict(list)
    members=[]
    for j,h in enumerate(P.children):
        members.append(set(P.bundles[j] if h is None else nodes[h].bundles[0]))
    for j,B in enumerate(P.bundles):
        for e in B:
            u=int(e in members[j-1])
            v=int(e not in members[j])
            nexts[(j-1)%3,u].append(((j,v),e))
    if rng:
        for L in nexts.values():rng.shuffle(L)
    rows=[]
    while any(nexts.values()):
        node=next(k for k,L in nexts.items() if L)
        seen={};trail=[]
        while node not in seen:
            seen[node]=len(trail)
            target,label=nexts[node].pop()
            trail.append((node,target,label))
            node=target
        for a,b,e in trail[:seen[node]]:nexts[a].append((b,e))
        cycle=trail[seen[node]:]
        require(len(cycle) in (3,6),'simple cycle')
        chosen=[[] for _ in range(3)]
        for _,(j,v),e in cycle:chosen[j].append(e)
        if len(cycle)==3:
            block=({}, {})
            for B in chosen:token(block,B[0],3,4)
            rows.append(block)
        else:
            # Split bundle 2. At the corner between 0 and 1 choose
            # opposite physical groups for the two unsplit colors.
            if (chosen[0][0] in members[0])==(chosen[1][0] in members[0]):
                chosen[1].reverse()
            for k in (0,1):
                block=({}, {})
                for B in chosen[:2]:
                    token(block,B[k],3)
                    token(block,B[1-k],0,4)
                token(block,chosen[2][k],5)
                token(block,chosen[2][1-k],6)
                rows.append(block)
    require(len(rows)==q,'root blocks')
    for row in rows:
        for j,B in enumerate(P.bundles):
            require(color(row,B)==3 and color(row,members[j]),'root totals')
    return rows


def verify(n,E,q,walks):
    require(len(walks)==3*q,'row count')
    uses=[0]*len(E)
    for w in walks:
        deg=[0]*n
        groups=[{i} for i in range(n)]
        require(len(w)==len(E),'length')
        for j,(u,v,p) in enumerate(E):
            z=w[j]
            require(type(z) is int and z>=int(p==q),'multiplicity')
            if z:
                deg[u]+=z;deg[v]+=z
                uses[j]+=z
                both=groups[u]|groups[v]
                for t in both:groups[t]=both
        require(min(deg)>0 and all(v%2==0 for v in deg) and len(groups[0])==n,'walk')
    require(uses==[4*p for u,v,p in E],'edge loads')


def triples(n,E,q,nodes=None,root=None,rng=None,stats=None):
    edges=[];idx=[]
    for j,(u,v,w) in enumerate(E):
        require(type(w) is int and 1<=w<=q and 0<=u<v<n,'edge')
        edges.extend([(u,v)]*w)
        idx.extend([j]*w)
    if stats is None:stats=Counter()
    if nodes is None:nodes=hierarchy(n,edges,q)
    if root is not None:nodes=reroot(nodes,root)
    blocks=initialize(nodes,q,rng)
    for i in reversed(range(len(nodes)-1)):
        D=info(nodes,i)
        stats['P' if passes(D[2]) else 'outside_P']+=1
        extend(blocks,*nodes[i].bundles,D,rng,stats)
    walks=[]
    require(set().union(*(set(bits) for bits,doubled in blocks))==set(range(len(edges))),'assignment')
    for bits,doubled in blocks:
        for t in range(3):
            W=[0]*len(E)
            for k,b in bits.items():
                W[idx[k]]+=((b>>t)&1)+2*((doubled.get(k,0)>>t)&1)
            walks.append(W)
    verify(n,E,q,walks)
    return walks
