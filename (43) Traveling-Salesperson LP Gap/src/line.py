"""Exact line-graph construction. See notes/line-graphs.md and line-extensions.md.

This small-case implementation enumerates perfect matchings and pairs of
spanning trees. It is intended for testing the construction, not for its
asymptotic running time. Graphs are ordered adjacency lists, zero based.
"""
from collections import Counter,defaultdict
from itertools import combinations,product
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm

def must(c,*a):
    if not c:raise ValueError(a)

def edge(i,j):return (min(i,j),max(i,j))
def graph(n,E):
    A=[set() for _ in range(n)]
    for i,j in E:
        must(0<=i<j<n and j not in A[i])
        A[i].add(j);A[j].add(i)
    must(all(len(h)==3 for h in A))
    return tuple(tuple(sorted(h)) for h in A)

def edge_list(G):
    return tuple((i,j) for i,row in enumerate(G) for j in row if j>i)

def line(G):
    E=edge_list(G)
    idx={e:i for i,e in enumerate(E)}
    H=[];link={}
    for z,A in enumerate(G):
        for a,b in combinations(A,2):
            link[z,a,b]=link[z,b,a]=len(H)
            H.append(edge(idx[edge(z,a)],idx[edge(z,b)]))
    return H,link

def matchings(G):
    def rec(W):
        if not W:yield ();return
        i=min(W)
        for j in G[i]:
            if j in W:
                for t in rec(W-{i,j}):yield ((i,j),)+t
    yield from rec(set(range(len(G))))

def mates(M):
    return {i:j for a,b in M for i,j in [(a,b),(b,a)]}

def check_mix(G,mix):
    counts=Counter()
    for M,w in mix:
        must(w>0 and len(mates(M))==len(G)==2*len(M))
        for e in M:counts[e]+=w
    must(set(counts)==set(edge_list(G)) and set(counts.values())=={Q(1,3)})
    return tuple(mix)

@lru_cache(maxsize=100)
def mix_for(G,seed=0):
    import numpy as np
    from scipy.optimize import linprog
    P=list(matchings(G))
    rows=[[int(e in M) for M in P] for e in edge_list(G)]
    c=np.random.default_rng(seed).uniform(-1,1,len(P)) if seed else np.zeros(len(P))
    sol=linprog(c,A_eq=rows,b_eq=[1]*len(rows),method='highs-ds')
    must(sol.success,G)
    return check_mix(G,[(M,Q(float(w)).limit_denominator(10**6)/3)
                         for M,w in zip(P,sol.x) if w>1e-9])

def bitrows(n,eq,biased):
    """Use one threshold, then pairwise independent signs for the components."""
    cuts=sorted({Q(0),Q(1)}|{(Q(z)+1)/2 for i,j,z in biased})
    must(cuts[0]==0 and cuts[-1]==1)
    for t,h in zip(cuts,cuts[1:]):
        A=[[] for i in range(n)]
        for i,j,z in list(eq)+[(a,b,int(t>=(Q(c)+1)/2)) for a,b,c in biased]:
            A[i].append((j,z));A[j].append((i,z))
        groups=[];fixed=[None]*n
        for i in range(n):
            if fixed[i] is not None:continue
            nodes=[i];fixed[i]=0;group=0
            for j in nodes:
                group|=1<<j
                for b,z in A[j]:
                    if fixed[b] is None:fixed[b]=fixed[j]^z;nodes.append(b)
                    must(fixed[b]==fixed[j]^z)
            groups.append(group)
        y0=sum(1<<i for i,z in enumerate(fixed) if z)
        rows=1<<len(groups).bit_length()
        for k in range(rows):
            v=y0
            for i,g in enumerate(groups,1):
                if (i&k).bit_count()%2:v^=g
            yield v,(h-t)/rows

def next_out(G,r,prev):
    a,b=r;x,y=prev
    c,=set(G[a])-{b,x};d,=set(G[b])-{a,y}
    return c,d

def shape(G,p):
    if p is None:return 'center',None
    u,v=p
    A=set(G[u])-{v};B=set(G[v])-{u}
    if A&B:
        w,=A&B
        return 'triangle',w
    squares=[(x,y) for x in sorted(A) for y in sorted(B) if y in G[x]]
    if len(squares)<2 or len(set(sum(squares,())))<4:return 'single',None
    must(len(squares)==2)
    R=[squares[0],p,squares[1]]
    while True:
        c,d=next_out(G,R[-1],R[-2])
        if d not in G[c]:return 'strip',R
        if {c,d}==set(R[0]):
            must(2*len(R)==len(G))
            twist=(c,d)!=R[0]
            return ('odd' if len(R)%2 else 'twist' if twist else 'prism'),R[1:]+[(c,d)]
        must(not set(sum(R,()))&{c,d})
        R.append((c,d))

def rail_mix(G,R,offset):
    # offset=1 on an even prism, 0 on an even twisted ladder.
    r=len(R)
    P=[tuple(sorted(edge(a,b) for a,b in R))]
    Z=R+[R[0][::-1] if not offset else R[0]]
    for t in [0,1]:
        P.append(tuple(sorted(edge(Z[i][j],Z[i+1][j]) for j in range(2)
                            for i in range((t+j*offset)%2,r,2))))
    return check_mix(G,[(M,Q(1,3)) for M in P])

def decomp(G,p,mode,seed=0):
    kind,R=shape(G,p)
    if kind in ['prism','twist']:
        P=rail_mix(G,R,int(kind=='prism'))
    else:P=mix_for(G,seed)
    if mode==0:return kind,R,P,{}
    u,v=p
    if kind=='triangle':return kind,R,P,{}
    if kind=='twist' and mode==2:return kind,R,P,{}
    if kind=='twist':
        # Prongs p and R[1] receive the same crossing bias.
        a,b=R[1]
        return kind,R,P,{M:[(u,v,mode)] for M,w in P if mates(M)[u]==a}
    W=defaultdict(list)
    if kind in ['single','prism']:
        a=min(set(G[u])-{v});b=min(set(G[v])-{u})
    elif kind=='odd':a,b=R[1]
    else:a,b=R[0]
    clean=[]
    for M,w in P:
        d=mates(M)
        if d[u]!=v and d[u] not in G[d[v]]:clean.append((M,w))
    z=sum(w for M,w in clean)
    if z>=Q(1,3):
        for M,w in clean:
            d=mates(M)
            sign=(-1)**((d[u]==a)+(d[v]==b))
            W[M].append((u,v,mode*sign/(3*z)))
        return kind,R,P,W
    must(kind in ['strip','odd'],kind,R)
    if kind=='odd':
        pieces=[(R[i],R[(i+1)%len(R)],Q((-1)**i,6)) for i in range(len(R))]
    else:
        for M,w in clean:
            d=mates(M)
            sign=(-1)**((d[u]==a)+(d[v]==b))
            W[M].append((u,v,mode*sign))
        pieces=[(R[i],R[i+1],(Q(1,3)-z)*(-1)**(i-1)) for i in range(1,len(R)-1)]
        pieces.append((R[-1],next_out(G,R[-1],R[-2]),-pieces[-1][-1]))
    for (i,j),(a,b),bump in pieces:
        # Adjacent rungs may be reversed across an odd twisted closure.
        if a not in G[i]:a,b=b,a
        must(a in G[i] and b in G[j])
        active=[(M,w) for M,w in P if mates(M)[i]==a and mates(M)[j]==b]
        alpha=sum(w for M,w in active)
        must(alpha>=abs(bump))
        for M,w in active:W[M].append((i,j,mode*bump/alpha))
    return kind,R,P,W

def scenarios(G,p,mode,seed=0):
    kind,R,P,W=decomp(G,p,mode,seed)
    if p is not None:u,v=p
    for M,w in P:
        D=mates(M)
        ordinary=[(i,j,1) for i,j in M]
        if mode==0:
            yield M,w,ordinary,[],None
        elif kind=='twist' and mode==2 and p in M:
            yield M,w,ordinary,[],None
        elif kind=='twist' and mode==2:
            yield M,w/2,ordinary,[],None
        elif p in M:
            options=(p,edge(*R[1])) if kind=='twist' else (p,None)
            for z in options:
                corr=list(W.get(M,[]))
                if z and kind=='triangle':corr=[(u,R,-mode)]
                yield M,w/2,[(a,b,int((a,b)!=z)) for a,b in M],corr,None
        elif kind=='triangle':
            yield M,w,ordinary,[(u,v,Q(-mode,2))],None
        else:
            used=set()
            for i,j,z in W.get(M,[]):
                must(i!=D[j] and not used&{i,j,D[i],D[j]})
                used.update([i,j,D[i],D[j]])
            yield M,w,ordinary,W.get(M,[]),None
    if kind=='twist' and mode==2:
        Z=R+[R[0][::-1]]
        for t in [0,1]:
            # Mono endpoint z, both rails there supplied, the other endpoint independent.
            z=R[0][t]
            special=[edge(Z[i][j],Z[i+1][j]) for j in range(2)
                     for i in range((t+j)%2,len(R),2)]
            yield tuple(sorted(special+[p])),Q(1,6),[(i,j,1) for i,j in special],[],z

def components(n,edges):
    lab=list(range(n))
    for i,j in edges:
        a,b=lab[i],lab[j]
        if a!=b:lab=[a if t==b else t for t in lab]
    return len(set(lab))

@lru_cache(maxsize=5000)
def trees(G,M,p):
    F=set(edge_list(G))-set(M)
    d=components(len(G),F)-1
    links=[e for e in M if p is None or not set(e)&set(p)]
    def valid(t):return components(len(G),list(F)+list(t))==1
    T=[t for t in combinations(links,d) if valid(t)]
    for x in T:
        for y in T:
            if not set(x)&set(y):return x,y
    raise ValueError(('no tree packing',G,M,p))

def walks(G,p,mode,seed=0):
    """p is an edge of cubic G, or None. mode=0 is U, +/-1 the two
       crossings, 2 the within bias only on the even twisted ladder."""
    H,link=line(G)
    outcome=Counter()
    for M,w,eq,biased,mono in scenarios(G,p,mode,seed):
        D=mates(M)
        if mono is not None:
            for e in M:
                if mono in e:D[e[0]^e[1]^mono]=mono
        T=trees(G,M,p) if mono is None else ((),())
        for y,prob in bitrows(len(G),eq,biased):
            def yes(z):return (y>>z)&1
            F=0
            for z,adj in enumerate(G):
                for a,b in combinations(adj,2):
                    take=yes(z) if z==mono or D[z] in (a,b) else 1-yes(z)
                    if take:F|=1<<link[z,a,b]
            repairs=[0]
            if mono is not None:
                if yes(mono):
                    repairs=[1<<link[z,mono,a] for z in G[mono] if z not in p
                             for a in G[z] if a!=mono]
            elif p is not None:
                if p in M and all(yes(z) for z in p):
                    repairs=[sum(1<<link[z,*sorted(set(G[z])-set(p))] for z in p)]
                for i,j in M:
                    if (i,j)!=p and not yes(i) and not yes(j):
                        must(repairs==[0])
                        repairs=[1<<link[z,c,a] for z,c in [(i,j),(j,i)] for a in G[z] if a!=c]
            for U in T:
                for t in range(2):
                    dbl=0
                    for i,j in U:
                        must(yes(i)!=yes(j))
                        z,c=(i,j) if not yes(i) else (j,i)
                        dbl|=1<<link[z,c,sorted(set(G[z])-{c})[t]]
                    for b in repairs:
                        must(not dbl&b)
                        outcome[F,dbl|b]+=w*prob/(4*len(repairs))
    s=lcm(*(a.denominator for a in outcome.values()))
    return [[int(s*c),f,b] for (f,b),c in sorted(outcome.items())]
