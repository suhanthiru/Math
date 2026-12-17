"""Exercise the arbitrary cut gluing algorithm, including a paired switch.

Use all unordered vertex bipartitions of each listed cubic graph through
the requested order. Include k=0. Some input words have extra internal
blanks, and the two named obstructions use an unrestricted minimum.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from random import Random

from check_unsat import read_graph
from glue import glue
from test_boundary import witnesses
from verify_construct import identify


def check(n,es,w,left,stats,cases):
    output = glue(n,es,w,left,stats)
    k,b = 0,0
    used = [set() for _ in range(n)]
    for i, ((x,y),c) in enumerate(zip(es,output,strict=True)):
        if (x in left)==(y in left):
            assert (c=='3') == (w[i]=='3')
        else:
            k += 1
            b += c=='3'
        if c!='3':
            assert c in '012'
            for v in x,y:
                assert c not in used[v]
                used[v].add(c)
    assert 2*b <= k and len(w)==len(output)
    cases[k,b] += 1
    return output


def main(limit):
    stats,cases = Counter(),Counter()
    diamond = [(0,1),(0,2),(0,3),(1,3),(2,3)]
    special = Counter()
    result = check(4,diamond,"12333",{0,1,2},special,Counter())
    assert special['paired']==1 and result.count('3')==1
    print('Paired interchange on the diamond:', result)
    controls = []
    total = 0
    rng = Random(171110906)
    for n in range(4,limit+1,2):
        words = Path(f'results/c{n}.min').read_text().splitlines()
        rows = Path(f'results/c{n}.g6').read_bytes().splitlines()
        for row,word in zip(rows,words,strict=True):
            m,es = read_graph(row)
            assert n==m
            if word=='UNSAT':
                controls.append(identify(n,es))
                cost,sol = witnesses(n,es,first=True)
                assert cost == 2
                word = next(iter(sol.values()))
            # Vary the order and orientation of the edges to exercise the
            # greedy port assignments and both directions of each path.
            order = list(range(len(es)))
            rng.shuffle(order)
            perm = [es[i][::rng.choice([1,-1])] for i in order]
            start = ''.join(word[i] for i in order)
            extra = ''.join(c if rng.randrange(3) else '3' for c in start)
            for mask in range(0,1<<n,2):
                left = {v for v in range(n) if mask>>v&1}
                check(n,perm,start,left,stats,cases)
                check(n,perm,extra,left,stats,cases)
                total += 1
        print('order',n,'graphs',len(rows),'cumulative bipartitions',total,flush=True)
    assert controls==['petersen','tietze']
    assert stats['cuts']==2*total
    print('controls',controls,'gluing operations',sorted(stats.items()))
    print('tight occurrences by k:',[(k,cases[k,k//2]) for k in sorted({a for a,_ in cases})])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--limit',type=int,choices=[12,14],default=12)
    main(ap.parse_args().limit)
