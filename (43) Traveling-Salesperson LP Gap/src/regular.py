"""Orderly generation of simple 4-regular graphs.  BLISS only merges isomorphs.
A state consists of the already exposed vertices P and all edges incident to P.
Extension exposes one further vertex and chooses all unknown neighbors.
"""
from itertools import combinations
import igraph as ig
from pathlib import Path
import time, sys, json


def generate(n, prime=True, verbose=False):
    # Dictionary key uses a canonical colored graph, values retain original labels.
    level = [((), 0)]
    V = range(n)
    for r in range(n):
        nxt = {}
        for E, P in level:
            d = [0]*n
            for a,b in E:
                d[a] += 1
                d[b] += 1
            # Can prioritize any unexposed vertex, since all extensions are tried.
            U = [i for i in V if not P>>i&1]
            u = max(U, key=d.__getitem__)
            R = P | 1<<u
            avail = [i for i in U if i!=u and d[i]<4]
            if 4-d[u] > len(avail): continue
            for S in combinations(avail,4-d[u]):
                if any(4-d[v]-(v in S)>len(avail)-1 for v in avail): continue
                B = E + tuple((u,v) if v>u else (v,u) for v in S)
                g = ig.Graph(n, B)
                if prime and r>=2:
                    # An overfull set of processed vertices cannot be repaired.
                    # Check only connected components of the exposed subgraph on P.
                    bad=False
                    if r+1<n-1:
                        for comp in g.induced_subgraph([i for i in V if R>>i&1]).connected_components():
                            if len(comp)<2: continue
                            vs=[i for i in V if R>>i&1]
                            sub=set(vs[j] for j in comp)
                            if sum((a in sub) != (b in sub) for a,b in B)<6:
                                bad=True
                                break
                    if bad: continue
                # Saturated vertices can be marked as exposed for isomorphism
                # only if the update of the state is also adjusted. Keep P explicit.
                col = [(R>>i)&1 for i in V] if len(B)<2*n else [0]*n
                # igraph 1.0 returns the old vertex at each new position.
                perm = [None]*n
                for new,old in enumerate(g.canonical_permutation(color=col)):
                    perm[old]=new
                key = (tuple(sorted(perm[i] for i in V if col[i])),
                       tuple(sorted((min(perm[a],perm[b]),max(perm[a],perm[b])) for a,b in B)))
                nxt.setdefault(key,(B,R))
        level = list(nxt.values())
        if verbose: print(r+1,len(level),flush=True)
    for E,_ in level:
        if not prime or is_prime(n,E):
            yield tuple(sorted(E))


def is_prime(n,E):
    # Trivial cuts have size four. All others must have size >= 6.
    # Smaller side of a bad cut is connected unless one of its pieces
    # already gives a bad cut. Enumerating all small sides suffices.
    adj=[0]*n
    for a,b in E:
        adj[a]|=1<<b
        adj[b]|=1<<a
    if any(m.bit_count()!=4 for m in adj): return False
    if n<8: return True  # simple, 4-regular: a size 2 or 3 set has >=6 outgoing
    for sz in range(4,n//2+1):
        for s in combinations(range(n),sz):
            mask=sum(1<<i for i in s)
            if sum((adj[i]&mask).bit_count() for i in s)>4*sz-6:
                return False
    return True

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        t0=time.perf_counter()
        gg=list(generate(n,True))
        print(n,len(gg),round(time.perf_counter()-t0,3),flush=True)
        Path(f"data/prime{n}.jsonl").write_text("".join(json.dumps(g,separators=(',',':'))+'\n' for g in gg),encoding='ascii')
