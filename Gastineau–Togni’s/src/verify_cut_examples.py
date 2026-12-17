"""Validate the saved sharp-cut examples, independent of their generator.

Use only the Python standard library. Prove the lower bound separately
by ordinary coloring searches on disjoint induced subgraphs. Verify
edge connectivity by finding three edge-disjoint paths from vertex zero
to each other vertex, using unit capacity flows.
"""
from collections import deque
from functools import cache
import json
from pathlib import Path
from verify_construct import validate


def reachable(adj,allowed):
    start = next(iter(allowed))
    hit, stack = {start},[start]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v in allowed and v not in hit:
                hit.add(v)
                stack.append(v)
    return hit == allowed


def flows(adj):
    for target in range(1,len(adj)):
        used = set()
        for _ in range(3):
            prev = {0:None}
            todo = deque([0])
            while todo and target not in prev:
                u = todo.popleft()
                for v in adj[u]:
                    if v in prev or (u,v) in used:
                        continue
                    prev[v] = u
                    todo.append(v)
            assert target in prev
            v = target
            while v != 0:
                u = prev[v]
                if (v,u) in used:
                    used.remove((v,u))
                else:
                    used.add((u,v))
                v = u
        net = [0]*len(adj)
        for x,y in used:
            assert y in adj[x] and (y,x) not in used
            net[x] += 1
            net[y] -= 1
        net[0] -= 3
        net[target] += 3
        assert not any(net)


@cache
def colorable(edges):
    """Try all ordinary three-edge-colorings by endpoint masks."""
    free = [7]*21
    def dfs(rest):
        if not rest:
            return True
        x,y = min(rest,key=lambda e:(free[e[0]]&free[e[1]]).bit_count())
        options = free[x]&free[y]
        remaining = rest-{(x,y)}
        while options:
            flag = options&-options
            options ^= flag
            free[x] ^= flag
            free[y] ^= flag
            if dfs(remaining):
                return True
            free[x] |= flag
            free[y] |= flag
        return False
    return dfs(set(edges))


def ordinary(n,es,w):
    assert len(w)==len(es) and set(w) <= set('0123')
    seen = set()
    for (x,y),c in zip(es,w,strict=True):
        if c=='3':
            continue
        for v in x,y:
            assert (v,c) not in seen
            seen.add((v,c))


def check(row):
    k = row['k']
    m = k//2
    es = [tuple(e) for e in row['edges']]
    side = row['side']
    n = len(side)
    assert n==22*m-2 and set(side)==set("01")
    assert validate(n,es,row['packing'])==m
    A = [set() for _ in side]
    cut, touched = set(),set()
    for i,(x,y) in enumerate(es):
        A[x].add(y)
        A[y].add(x)
        if side[x]!=side[y]:
            assert {x,y}.isdisjoint(touched)
            touched.update((x,y))
            cut.add(i)
    assert len(cut)==k
    for v in range(n):
        assert len(A[v])==3
        ring = [x for u in A[v] for x in A[u] if x!=v]
        assert len(set(ring))==6 and set(ring).isdisjoint(A[v])
    for b in '01':
        assert reachable(A,{v for v,label in enumerate(side) if label==b})
    flows(A)
    s,t = row['shores'],row['combined']
    ordinary(n,es,s)
    ordinary(n,es,t)
    assert {i for i,c in enumerate(s) if c=='3'}==cut
    assert {i for i,c in enumerate(t) if c=='3'}<=cut and t.count('3')==m
    for b in range(m):
        p=m-2+21*b
        inside=tuple((x-p,y-p) for x,y in es if p<=x<y<p+21)
        assert not colorable(inside)


def main():
    rows = json.loads(Path('proofs/cut_examples.json').read_text(encoding='ascii'))
    assert [r['k'] for r in rows]==[*range(4,22),32,33,64,65,128,129]
    for row in rows:
        check(row)
        print('k',row['k'],'order',len(row['side']),'verified resistance',row['k']//2,flush=True)
    print('Checked both shores, cut matching, girth >= 5, edge connectivity 3,')
    print('gluing, optimal packing and uncolorable induced subgraphs.',colorable.cache_info())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
