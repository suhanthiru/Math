"""Check the cycle-rank strengthening and its local reductions.

Use --census after rank.rs and verify_rank.py to check the global conclusions
on all min-degree-two graphs through order sixteen. Without --census there
are no dependencies outside the Python standard library.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from pathlib import Path

from check_unsat import read_graph
from verify_construct import validate, identify

COLORS = range(3)


def fork():
    """The five boundary incidences of a path with one deficient end.

    Try all internal edge colors, omitting b or c completely. For a failed
    word try every possible second incidence of the two-color path.
    """
    for ab, bc in product((0,1),repeat=2):
        nodes = 'xa' + 'p'*ab + 'b' + 'q'*bc + 'c'
        edges = list(zip(nodes, nodes[1:]))
        def possible(missing):
            es = [(x,y) for x,y in edges if missing not in (x,y)]
            for colors in product(COLORS, repeat=len(es)):
                palette = {x: set(COLORS) for x in nodes}
                for (x,y), c in zip(es,colors,strict=True):
                    if c not in palette[x] or c not in palette[y]:
                        break
                    palette[x].remove(c)
                    palette[y].remove(c)
                else:
                    for w in product(*(palette[x] for x in 'xabcc')):
                        if missing == 'c' or w[-2] != w[-1]:
                            yield w
        good = set(possible('b')) | set(possible('c'))
        bad = set(product(COLORS, repeat=5)) - good
        assert bad == {(a,l,a,v,v) for a,l,v in product(COLORS, repeat=3)
                       if a != l and not ab}
        changes = 0
        for w in bad:
            a,l = w[:2]
            for i in [None,0,2,3,4]:
                after = list(w)
                after[1] = a
                if i is not None:
                    if w[i] not in (a,l):
                        continue
                    after[i] = a if w[i] == l else l
                changes += 1
                assert tuple(after) in good
        print(nodes, len(good), 'immediate,', len(bad), 'other,',
              changes, 'possible path exchanges')


def matching(vertices, edges):
    if not vertices:
        yield []
        return
    a, *rest = vertices
    for b in rest:
        if (a,b) not in edges and (b,a) not in edges:
            for other in matching([x for x in rest if x != b],edges):
                yield [(a,b)] + other


def generate(name):
    """Eight-vertex graphs left on removing an independent set
    whose vertices have disjoint two-element neighborhoods.
    """
    edges = []
    n = 0 if len(name)<3 else 2
    def path(a,b,length):
        nonlocal n
        for j in range(length-1):
            edges.append((a,n))
            a,n = n,n+1
        edges.append((a,b))
    if len(name)<3:
        for k in name:
            x = n
            n += 1
            path(x,x,int(k))
    elif name == '414':
        path(0,0,4)
        path(0,1,1)
        path(1,1,4)
    else:
        for k in name:
            path(0,1,int(k))
    assert n == 8
    return edges


def checked_signatures(es):
    """Enumerate 3^|E| assignments and record every vector of free colors."""
    signatures = set()
    for w in product(COLORS, repeat=len(es)):
        seen = [0]*8
        for (u,v),c in zip(es,w,strict=True):
            if (seen[u]|seen[v]) >> c & 1:
                break
            seen[u] |= 1 << c
            seen[v] |= 1 << c
        else:
            signatures.add(tuple(7 ^ mask for mask in seen))
    return signatures


def eight():
    total = 0
    for name in ('135','144','225','234','333','414','8','44'):
        es = generate(name)
        ends = [x for x in range(8) if sum(x in e for e in es)==2]
        sigs = checked_signatures(es)
        counts = [sum(all(row[a]!=row[b] for a,b in pairs) for row in sigs)
                  for pairs in matching(ends,es)]
        assert counts and min(counts) > 0
        print(name,len(counts),'matchings, minimum number of signatures',
              min(counts),'maximum',max(counts))
        total += len(counts)
    assert total == 107
    print('Verified all',total,'matchings.')


def subcubic():
    with Path('.cache/rank16.tsv').open('rb') as f:
        for row in f:
            raw, _, word = row.rstrip().split(b'\t')
            yield raw,word.decode('ascii')


def cubic():
    for n in range(4,19,2):
        graphs = Path(f'results/c{n}.g6').read_bytes().splitlines()
        words = Path(f'results/c{n}.min').read_text().splitlines()
        yield from zip(graphs,words,strict=True)

def census(stream):
    from igraph._igraph import GraphBase
    from verify_rank import key, components, D, B
    cases = Counter()
    equal = Counter()
    close = Counter()
    early = []
    for raw,word in stream:
        n,es = read_graph(raw)
        if word == 'UNSAT':
            early.append(identify(n,es))
            continue
        g = GraphBase(n,es)
        bridges = g.bridges()
        r = word.count('3')
        is_cubic = 2*len(es)==3*n
        case = 'with bridge' if bridges else 'cubic' if is_cubic else 'noncubic'
        cases[case] += 1
        if not r:
            continue
        assert r == validate(n,es,word)
        a = 0
        if bridges:
            g.delete_edges(bridges)
        tight = True
        for part in components(g):
            h = g.induced_subgraph(part)
            size = h.vcount()
            if size == 1:
                continue
            if size == 5 and key(h) == D:
                a += 1
                continue
            if size == 7 and sorted(h.degree()) == [2]+[3]*6:
                continue
            if size == 9 and key(h) == B:
                continue
            tight = False
        gap = len(es)-n+1+a-4*r
        assert gap >= 0, (raw,word,r,a)
        if case != 'cubic':
            assert tight == (gap == 0), (raw,word,r,a)
        else:
            assert n <= 14 or 8*r <= n
        if not gap:
            equal[case,n,r,a] += 1
        if gap <= 2:
            close[case,gap,r] += 1
    assert early == ['petersen','tietze']
    print('Cases:', sorted(cases.items()),'exceptions',early)
    print('Tight by class, order, resistance and number of D pieces:',sorted(equal.items()))
    print('Near equality by class, gap and resistance:',sorted(close.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--census',action='store_true')
    args = ap.parse_args()
    fork()
    eight()
    if args.census:
        census(cubic())
        census(subcubic())
