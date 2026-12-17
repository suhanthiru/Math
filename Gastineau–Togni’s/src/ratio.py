"""Certificates for the small critical-graph test in the resistance paper.

A graph has t full vertices numbered from zero and d independent
degree-two vertices with disjoint pairs of neighbors. Delete the
latter to obtain F, then add each pair back through a fresh vertex.
Print a three-edge-coloring or a copy of B = Petersen minus a vertex.
No graph is removed by an isomorphism test.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path

TARGET = Path('proofs/ratio.tsv')


def partitions(total, lower=4):
    if total == 0:
        yield ()
    for x in range(lower, total+1):
        for more in partitions(total-x,x):
            yield (x,)+more


def structures(t, d):
    """An explicit labeling of each possible F, or a row recursion at (8,2)."""
    if t == 8 and d == 2:
        deg = [2]*4+[3]*4
        nb = [set() for _ in deg]
        def rows(i):
            if i == len(deg):
                yield 'row', [(x,y) for x in range(t) for y in sorted(nb[x]) if x<y]
                return
            vs = [j for j in range(i+1,t) if deg[j] and (i,j) not in [(0,1),(2,3)]]
            for choice in combinations(vs,deg[i]):
                if any(nb[i]&nb[j] for j in choice):
                    continue
                if any(y in nb[x] for x,y in combinations(choice,2)):
                    continue
                for j in choice:
                    deg[j] -= 1
                    nb[i].add(j)
                    nb[j].add(i)
                yield from rows(i+1)
                for j in choice:
                    deg[j] += 1
                    nb[i].remove(j)
                    nb[j].remove(i)
        yield from rows(0)
        return
    def make(kind,lengths,cycles):
        es = []
        n = 2 if lengths else 0
        def path(i,j,k):
            nonlocal n
            for _ in range(k-1):
                es.append((i,n))
                i,n = n,n+1
            es.append((i,j))
        for i,k in enumerate(lengths):
            if kind == 'T' or i == 1:
                path(0,1,k)
            else:
                path(i//2,i//2,k)
        for k in cycles:
            x,n = n,n+1
            path(x,x,k)
        assert n == t
        name = kind+''.join(map(str,lengths))+''.join('-'+str(c) for c in cycles)
        return name, es
    if t == 2*d:
        for cycles in partitions(t):
            yield make('C',[],cycles)
    else:
        assert t == 2*d+2
        for outside in range(t+1):
            for cycles in partitions(outside):
                for i in range(1,t+1):
                    for j in range(i,t+1):
                        k = t+1-outside-i-j
                        if i+j>=4 and k>=j:
                            yield make('T',[i,j,k],cycles)
                        if i>=4 and k>=1:
                            yield make('D',[i,k,j],cycles)


def matchings(vs,es):
    if not vs:
        yield ()
        return
    i,*rest=vs
    for j in rest:
        if (i,j) in es or (j,i) in es:
            continue
        for more in matchings([x for x in rest if x!=j],es):
            yield ((i,j),)+more


def graphs(t,d,es):
    ends = [x for x in range(t) if sum(x in e for e in es)==2]
    assert len(ends)==2*d
    candidates = [((0,1),(2,3))] if (t,d)==(8,2) else matchings(ends,es)
    for pairs in candidates:
        aug = [tuple(sorted(e)) for e in es]+[(x,t+i) for i,pair in enumerate(pairs) for x in pair]
        seen = {0}
        while True:
            fresh = {y for e in aug if seen.intersection(e) for y in e}
            if seen == fresh:
                break
            seen = fresh
        yield sorted(aug) if len(seen)==t+d else None


def solution(n,es):
    colors = [-1]*len(es)
    free = [7]*n
    def search(active):
        if not active:
            return True
        a,i = min(((free[es[i][0]]&free[es[i][1]]).bit_count(),i) for i in active)
        if a==0:
            return False
        x,y = es[i]
        opts = free[x]&free[y]
        while opts:
            c = opts & -opts
            opts -= c
            colors[i] = c.bit_length()-1
            free[x]^=c
            free[y]^=c
            if search(active-{i}):
                return True
            free[x]^=c
            free[y]^=c
        return False
    if search(set(range(len(es)))):
        return ''.join(map(str,colors))
    # Find the hexagon and the three common neighbors of opposite pairs.
    nb = [set() for _ in range(n)]
    for x,y in es:
        nb[x].add(y)
        nb[y].add(x)
    def find(p):
        i=len(p)
        if i==9:
            return 'B'+''.join(f'{v:02x}' for v in p)
        if i==0:
            options = set(range(n))
        elif i<5:
            options = nb[p[-1]]
        elif i==5:
            options = nb[p[4]]&nb[p[0]]
        else:
            options = nb[p[i-6]]&nb[p[i-3]]
        for x in sorted(options-set(p)):
            if i>=6 or len(nb[x])==3:
                hit=find(p+[x])
                if hit:
                    return hit
    witness = find([])
    if not witness:
        raise ValueError(('uncolorable B-free graph',n,es))
    return witness


def build():
    codes={}
    for t,d in [(4,2),(6,2),(6,3),(8,2),(8,3),(8,4),(10,4),(10,5),(12,6)]:
        tally=Counter()
        for name,F in structures(t,d):
            tally['F'] += 1
            for es in graphs(t,d,F):
                tally['tests'] += 1
                if es is None:
                    continue
                code=''.join(f'{x:02x}{y:02x}' for x,y in es)
                assert code not in codes
                word=solution(t+d,es)
                codes[code]=word
                tally['B' if word[0]=='B' else 'colored'] += 1
        print(t,d, 'F',tally['F'],'tested',tally['tests'],'connected',
              tally['colored']+tally['B'],'colored',tally['colored'],'B',tally['B'],flush=True)
    print('Certificates:',len(codes))
    return ''.join(k+'\t'+codes[k]+'\n' for k in sorted(codes)).encode('ascii')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    data=build()
    if ap.parse_args().write:
        TARGET.write_bytes(data)
    else:
        assert data==TARGET.read_bytes()
