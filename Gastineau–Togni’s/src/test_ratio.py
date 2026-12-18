"""Try to falsify the excess bounds and the critical-graph induction.

Uses the previously verified rank and cubic records. A deletion test is
done for each remaining candidate edge until criticality fails or all pass.
No part of the induction uses these tests.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path

from igraph._igraph import GraphBase
from check_unsat import read_graph
from verify_construct import identify


def deletable(n,edges,r,k):
    """Can edge k be blank with at most r blanks in total?"""
    free = [7]*n
    def possible(rest,budget):
        if not rest:
            return True
        cnt,i=min(((free[edges[i][0]]&free[edges[i][1]]).bit_count(),i) for i in rest)
        x,y=edges[i]
        unassigned=rest-{i}
        bits=free[x]&free[y]
        while bits:
            c=bits&-bits
            bits-=c
            free[x]^=c
            free[y]^=c
            if possible(unassigned,budget):
                return True
            free[x]^=c
            free[y]^=c
        return budget>0 and possible(unassigned,budget-1)
    return possible(set(range(len(edges)))-{k},r-1)


def blocks(adj):
    """Find the vertex sets of B copies via hexagons and their opposite pairs."""
    result=set()
    def grow(path):
        if len(path)==6:
            if path[0] not in adj[path[-1]]:
                return
            extra=set()
            for i in range(3):
                opts=(adj[path[i]]&adj[path[i+3]])-set(path)
                assert len(opts)<=1
                extra.update(opts)
            if len(extra)==3:
                result.add(frozenset(path)|extra)
            return
        for x in adj[path[-1]]:
            if x>path[0] and x not in path and len(adj[x])==3:
                grow(path+[x])
    for x,a in enumerate(adj):
        if len(a)==3:
            grow([x])
    assert len(adj)<=18
    if any(a.isdisjoint(b) for a,b in combinations(result,2)):
        return 2
    return int(bool(result))


def input_records():
    with Path('.cache/rank16.tsv').open('rb') as f:
        for line in f:
            raw,_,word=line.rstrip().split(b'\t')
            yield raw,word
    yield from zip(Path('results/c18.g6').read_bytes().splitlines(),
                   Path('results/c18.min').read_bytes().splitlines(),strict=True)


def check():
    tally=Counter()
    states=Counter()
    values=Counter()
    for raw,word in input_records():
        n=raw[0]-63
        tally['records']+=1
        if word!=b'UNSAT' and b'3' not in word:
            continue # r=0, all numerical claims automatic
        n,es=read_graph(raw)
        if word==b'UNSAT':
            tally[identify(n,es)]+=1
            r=2
        else:
            r=word.count(b'3')
        if GraphBase(n,es).bridges():
            continue
        tally['bridgeless with positive resistance']+=1
        d=3*n-2*len(es)
        t=n-d
        excess=n-9*r
        score=excess-2*d+2
        values[d,r,excess]+=1
        assert excess >= (-8 if d==0 else -4 if d==1 else 0),raw
        if d==0 and n>=18:
            assert excess>=0
        critical=True
        for k in range(len(es)):
            tally['deletion tests']+=1
            if not deletable(n,es,r,k):
                critical=False
                break
        if not critical:
            assert excess>=0,raw
            continue
        tally['critical']+=1
        adj=[set() for _ in range(n)]
        for x,y in es:
            adj[x].add(y)
            adj[y].add(x)
        deficient=[i for i in range(n) if len(adj[i])==2]
        assert len(deficient)==d
        assert all(y not in adj[x] and adj[x].isdisjoint(adj[y])
                   for x,y in combinations(deficient,2))
        p=blocks(adj)
        tri=any(adj[x]&adj[y] for x,y in es)
        states[t,d,r,int(tri),p,score]+=1
        if d==0:
            assert score>=-4 or identify(n,es)=='petersen'
        elif n==5:
            assert (t,d,score)==(4,1,-4)
        else:
            assert score>=-2*p-2,raw
            if not tri and not p and (t,d)!=(6,1):
                assert score>=0,raw
    print('Totals',sorted(tally.items()))
    print('Counts by d, resistance, excess',sorted(values.items()))
    print('Critical by t,d,r,triangle,p,s')
    for key,num in sorted(states.items()):
        print(*key,':',num)
    assert tally['records']==1142786+41301
    assert tally['petersen']==tally['tietze']==1


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check()
