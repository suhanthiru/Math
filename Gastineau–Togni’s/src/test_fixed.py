"""Direct tests of the fixed-edge and bridge corollaries.

With --full, use every one- or two-edge deletion of a non-three-edge-
colorable connected cubic graph through order 14, including disconnected
remainders. Also test preserving all bridges at once through order 18.
"""
from collections import Counter
from itertools import combinations, product
from extremal import components
from pathlib import Path
import sys

from boundary import fix_edges
from check_unsat import read_graph
from test_boundary import witnesses
from verify_construct import validate


def split(n, remaining):
    adj = [[] for _ in range(n)]
    for u,v in remaining:
        adj[u].append(v)
        adj[v].append(u)
    seen, todo = {0}, [0]
    while todo:
        for y in adj[todo.pop()]:
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return len(seen) != n


def test(n, es, word, fixed):
    keep = {e: word[i] for i,e in enumerate(es) if e in fixed}
    # Give the routine a deliberately different order and orientation.
    final = fix_edges(n, es[::-1], word, [(v,u) for u,v in fixed])
    assert validate(n, es, final) == word.count('3')
    protected = {x for e in fixed for x in e}
    chosen = 0
    if fixed:
        remaining = set(es)-set(fixed)
        deg = Counter(v for p in remaining for v in p)
        choices = [[x for x in vs if deg[x] <= 2] for vs in components(n,remaining)]
        assert all(choices)
        for roots in product(*choices):
            result = fix_edges(n,es,word,fixed,roots=roots)
            assert validate(n,es,result) == word.count('3')
            avoid = protected | set(roots)
            for x,y in es:
                if x in roots or y in roots:
                    avoid.update((x,y))
            for i,e in enumerate(es):
                if e in keep:
                    assert result[i] == keep[e]
                if not avoid.isdisjoint(e):
                    assert result[i] != '3'
            chosen += 1
    for i,e in enumerate(es):
        if e in keep:
            assert final[i] == keep[e]
        if not protected.isdisjoint(e):
            assert final[i] != '3'
    return chosen


def cuts(n, es, counts):
    # Ignore distance both in the starting optimum and the equality test.
    cost, partials = witnesses(n, es)
    word = next(iter(partials.values()))
    neutral = set()
    for size in (1,2):
        for edges in combinations(es, size):
            rest = [e for e in es if e not in edges]
            left,_ = witnesses(n,rest)
            assert 0 <= cost-left <= size
            counts[(size,'all')] += 1
            if cost == left:
                counts[(size,'root assignments')] += test(n,es,word,edges)
                counts[(size,'split' if split(n,rest) else 'connected')] += 1
                if size == 1:
                    neutral.add(edges[0])
            elif size == 2 and neutral.issuperset(edges):
                counts[(size,'joint drop')] += 1


def run(full):
    # Removing the entire edge set also tests n isolated components.
    test(4,list(combinations(range(4),2)),'012210',list(combinations(range(4),2)))
    # Root edge, empty set, and adjacent pair in a non-cubic graph.
    test(1,[], '', [])
    test(2,[(0,1)],'0',[(0,1)])
    test(3,[(0,1),(0,2)],'01',[(0,1),(0,2)])
    counts = Counter()
    for order in range(10, 19 if full else 11, 2):
        graphs = Path(f'results/c{order}.g6').read_bytes().splitlines()
        opt = Path(f'results/c{order}.min').read_text().splitlines()
        for line, word in zip(graphs,opt,strict=True):
            if word != 'UNSAT' and '3' not in word:
                continue
            n,es = read_graph(line)
            assert n == order and es == sorted(es)
            if order <= 14:
                counts[(0,'inputs')] += 1
                cuts(n,es,counts)
            if word == 'UNSAT':
                continue
            bridges = [e for e in es if split(n,(a for a in es if a != e))]
            if bridges:
                counts[(0,'bridge root assignments')] += test(n,es,word,bridges)
                counts[(0,'graphs with bridges')] += 1
                counts[(0,'bridges')] += len(bridges)
        print('Through',order,sorted(counts.items()),flush=True)


if __name__ == '__main__':
    assert sys.argv[1:] in ([],['--full'])
    run('--full' in sys.argv)
