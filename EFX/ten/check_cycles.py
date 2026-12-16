"""Direct finite graph check of the leftover substitution arguments.
Enumerate every possible old graph and each individual witness choice for both
free items in the k=2 case. Ignore preference restrictions except reachability.
For k=1 independently derive the cyclic coverage from labelled graphs.
"""
from itertools import combinations,permutations,product
from functools import lru_cache
from collections import Counter
from pathlib import Path
import json
N=range(4)
E=tuple(permutations(N,2))
cycles=tuple(p for n in [2,3,4] for p in permutations(N,n) if p[0]==min(p))
def graph_candidates(sizes,k):
    # Each edge points in the direction of envy. Individual source condition.
    for mask in range(1<<12):
        arcs=tuple(pair for i,pair in enumerate(E) if mask&(1<<i))
        src=frozenset(N)-{j for i,j in arcs}
        if len(src)<=k or any(sizes[i]==1 for i in src):continue
        paths=set(arcs)
        for h in N:
            paths|={(i,j) for i,j in E+tuple((i,i) for i in N) if (i,h) in paths and (h,j) in paths}
        if any(i==j for i,j in paths):continue
        yield arcs,paths,src
def options(sizes,arcs,paths,src):
    d={}
    for j in N:
        if j in src:
            d[j]=[(i,r) for i in N if i!=j and (j,i) not in paths for r in range(1,sizes[j])]
        else:
            d[j]=[(i,0) for i,h in arcs if h==j]
    return d
def exchangeable(sizes,cy,links):
    # Each link at a target records its incoming label (0 for old) and #items.
    # Test all ways to spend the labels or replace by the tail's unused item.
    choices=[]
    for at,j in enumerate(cy):
        label,r=links[at]
        prevlabel,s=links[at-1]
        if not label:continue
        i=cy[at-1]
        choices.append([label])
        if prevlabel and r==1 and sizes[i]==s+1 and (sizes[i]==2 or prevlabel==label):
            choices[-1].append(None)
    for spending in product(*choices):
        named=tuple(q for q in spending if q is not None)
        if len(named)==len(set(named)):return True
    return False
@lru_cache(None)
def resolves(sizes,arcs,marked):
    # Do not assume the two colors have the same claimant; try all actual cycles.
    data={(a,b):[(0,0)] for a,b in arcs}
    for a,b,label,r in marked:data.setdefault((a,b),[]).append((label,r))
    for cy in cycles:
        slots=[data.get((cy[t-1],j),[]) for t,j in enumerate(cy)]
        for links in product(*slots):
            if exchangeable(sizes,cy,links):return True
    return False
def k2():
    tested=Counter()
    for sizes in product([1,2,3],repeat=4):
        if sum(sizes)!=8:continue
        for arcs,paths,src in graph_candidates(sizes,2):
            ways=options(sizes,arcs,paths,src)
            slots=[[(i,j,f,r) for i,r in ways[j]] for f in [1,2] for j in src]
            for marked in product(*slots):
                if not resolves(sizes,arcs,marked):raise ValueError((sizes,arcs,marked))
                tested[str(sorted(sizes)),len(src)]+=1
            resolves.cache_clear()
    print('two free goods',tested,sum(tested.values()),flush=True)
def canonical(sizes,cy,links):
    turns=[]
    for n in range(len(cy)):
        p=cy[n:]+cy[:n]
        rem=''.join(map(str,sorted(sizes[i] for i in N if i not in p)))
        code='T'+''.join(str(sizes[i]) for i in p)+rem+'s'+''.join(str(links[cy.index(i)][1]) for i in p)+'x'*len(rem)
        turns.append(code)
    # Code uses a different lexicographic priority, recover the
    # representative ordered by (size,consumed count) at each position.
    return min(turns,key=lambda t:tuple(zip(t[1:5],t[6:])))
def k1():
    hypotheses={};outside=set()
    for shapes in [(1,2,2,4),(1,2,3,3),(2,2,2,3)]:
        for sizes in set(permutations(shapes)):
            for p in cycles:
                # Every vertex on a chosen cycle has a unique incoming link.
                for links in product(*[[(0,0)]+[(1,k) for k in range(1,sizes[j])] for j in p]):
                    if sum(a for a,b in links)<2:continue
                    code=canonical(sizes,p,links)
                    b=exchangeable(sizes,p,links)
                    if hypotheses.setdefault(code,b)!=b:raise ValueError('rotation')
                    if not b:outside.add(code)
    if not (len(hypotheses)==142 and len(outside)==87):raise ValueError(Counter(hypotheses.values()))
    if set((Path(__file__).resolve().parent/'cycles.txt').read_text().split())!=outside:raise ValueError('uncovered cycle')
    print('one free good',len(hypotheses),len(hypotheses)-len(outside),len(outside))
    return outside
if __name__=='__main__':k2();k1()
