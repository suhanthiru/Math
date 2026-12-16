"""Exhaust the two- and three-edge cuts of the small cubic census.

Include disconnected shores and repeated endpoints. A cut is an unordered
bipartition, so take the side containing vertex zero first. Enumerate every
signature of an unrestricted optimum on each shore separately. Compare
with the independently certified resistance of the whole graph.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

from check_unsat import read_graph
from lower import lower
from test_boundary import witnesses
from verify_construct import identify, validate


def cuts(n, es):
    # Enumerate all subsets of the vertices other than zero in Gray order.
    # Flipping a vertex toggles precisely its incident edges.
    stars = [0] * n
    for i,(x,y) in enumerate(es):
        stars[x] |= 1 << i
        stars[y] |= 1 << i
    ports, side = 0, 0
    for i in range(1,1 << (n-1)):
        v = (i & -i).bit_length()
        side ^= 1 << v
        ports ^= stars[v]
        if ports.bit_count() in (2,3):
            pos = [e for e in es if ((side >> e[0]) ^ (side >> e[1])) & 1]
            assert len(pos) == ports.bit_count()
            yield side, pos


@lru_cache(5000)
def relations(n, es, ends):
    k, sols = witnesses(n, es)
    words = set()
    for sig in sols:
        # Every vacancy at a shore vertex is a distinct port. Permute
        # the absent colors in all possible orders at that vertex.
        vs = sorted(set(ends))
        assert all(len(sig[x]) == ends.count(x) for x in range(n))
        for entry in product(*(permutations(sig[x]) for x in vs)):
            it = {x:iter(row) for x,row in zip(vs,entry,strict=True)}
            words.add(tuple(next(it[x]) for x in ends))
    assert words
    if len(ends) == 3:
        assert any(len(set(w)) > 1 for w in words)
    return k,words


def shore(n,es,mask,ports):
    ren = {x:i for i,x in enumerate(x for x in range(n) if mask >> x & 1)}
    inside = tuple((ren[x],ren[y]) for x,y in es if x in ren and y in ren)
    ends = tuple(ren[x if x in ren else y] for x,y in ports)
    return relations(len(ren),inside,ends)


def check(n, raw, word, log):
    size, es = read_graph(raw)
    assert n == size
    if word == 'UNSAT':
        identify(n,es)
        total = 2
    else:
        total = validate(n,es,word)
        lower(n,es,total)
    full = (1 << n)-1
    for right, ports in cuts(n,es):
        left = right ^ full
        u, A = shore(n,es,left,ports)
        v, B = shore(n,es,right,ports)
        d = int(A.isdisjoint(B))
        assert total == u+v+d, (raw,ports,A,B,total,u,v)
        if d:
            assert any(sum(x!=y for x,y in zip(a,b,strict=True)) == 1
                       for a in A for b in B)
        log[len(ports),d] += 1


def census(limit):
    totals = Counter()
    graphs = 0
    for n in range(4,limit+1,2):
        data = Path(f'results/c{n}.g6').read_bytes().splitlines()
        words = Path(f'results/c{n}.min').read_text().splitlines()
        log = Counter()
        for raw,word in zip(data,words,strict=True):
            check(n,raw,word,log)
        print(n,len(data),'classes, counts by (cut size, excess)',sorted(log.items()),flush=True)
        totals.update(log)
        graphs += len(data)
    print('Checked',graphs,'graphs,',sum(totals.values()),'bipartitions.')
    print('Total by (cut size, excess)',sorted(totals.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--limit',type=int,choices=range(4,19,2),default=14)
    census(ap.parse_args().limit)
