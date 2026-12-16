"""Check all feasible missing-color patterns with every eligible root.

An independent backtracking search records the union of roots attainable
by all optimal packings for each pattern. Then run the actual conversion
on one optimal partial coloring for each pattern and every such root.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import permutations
from pathlib import Path

from boundary import preserve
from check_unsat import read_graph
from test_boundary import atlas, deleted, witnesses
from verify_construct import validate


def inspect(n, es, start, root, signature, cost, stats):
    word = preserve(n, es, start, signature, stats, root=root)
    assert validate(n,es,word) == cost
    near = {root}
    for e in es:
        if root in e:
            near.update(e)
    for (x,y),c in zip(es,map(int,word),strict=True):
        if c == 3:
            assert x not in near and y not in near
        else:
            assert c not in signature[x] and c not in signature[y]


def exhaustive(n, es, counts, stats):
    es = sorted(es)
    k, sols, valid, targets = witnesses(n, es, joint=True)
    assert sols.keys() == valid.keys()
    for sig, word in sols.items():
        assert targets == valid[sig], (n,es,sig,word,targets-valid[sig])
        for x in targets:
            inspect(n,es,word,x,sig,k,stats)
    counts[k,'graphs'] += 1
    counts[k,'patterns'] += len(sols)
    counts[k,'rooted patterns'] += len(sols)*len(targets)


def triangles(stats):
    # A triangle bearing a single deficient vertex, with a K4-e
    # across its remaining spokes. The seven vertices force one blank.
    f = {(0,1):3,(0,2):1,(1,2):2,(1,3):0,(2,4):0,
         (3,5):1,(3,6):2,(4,5):2,(4,6):1,(5,6):0}
    for perm in permutations(range(3)):
        colors = (*perm,3)
        start = ''.join(str(colors[f[e]]) for e in sorted(f))
        inspect(7,sorted(f),start,0,[(perm[0],)]+[()]*6,1,stats)
    assert stats['root triangle'] == 6


def turn_example():
    # P minus a vertex, joined to the subdivided K4 by the edge
    # (8,9). The first polygon has a restricted position at 0.
    # Its cycle neighbor 4 meets position 9 at the center 8.
    return 14, {(0,1):1,(1,2):2,(2,3):1,(3,4):2,(0,4):3,
                (0,5):0,(3,6):0,(1,7):0,(4,8):0,
                (5,6):1,(6,7):2,(7,8):1,(8,9):2,
                (9,10):0,(10,11):1,(11,12):0,(12,13):1,(9,13):3,(10,12):2,(11,13):2}


def turns(stats):
    n,f = turn_example()
    k,_ = witnesses(n,sorted(f),first=True)
    assert k == 2
    for perm in permutations(range(3)):
        colors = (*perm,3)
        start = ''.join(str(colors[f[e]]) for e in sorted(f))
        sig = [() for _ in range(n)]
        sig[2],sig[5] = (perm[0],),(perm[2],)
        inspect(n,sorted(f),start,5,sig,k,stats)
    assert stats['root center turn'] == 6


def quick(stats):
    triangles(stats)
    turns(stats)
    c = Counter()
    for n,es in [(1,[]), (2,[(0,1)]), (4,[(0,1),(0,2),(1,2),(2,3)])]:
        exhaustive(n,es,c,stats)
    for name in ('petersen','tietze'):
        n,es = read_graph(Path(f'proofs/{name}.g6').read_bytes().strip())
        for deleted_vertex in range(n):
            smaller = [(x-(x>deleted_vertex),y-(y>deleted_vertex)) for x,y in es
                       if deleted_vertex not in (x,y)]
            exhaustive(n-1,smaller,c,stats)
    print('Targeted joint checks',sorted(c.items()),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--full',action='store_true')
    args = ap.parse_args()
    stats = Counter()
    quick(stats)
    if args.full:
        atlas(stats,test=exhaustive)
        deleted(14,stats,test=exhaustive)
    print('Joint checks passed. Moves',sorted(stats.items()))
