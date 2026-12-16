"""Challenge the conversion with a specified vertex of degree at most two.

Run without arguments for planted switches and every placement in the gap
test. With --full, also use small graphs, minimum partial colorings, all
rooted side occurrences through order 15 and larger structured inputs.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
from random import Random

from check_unsat import read_graph
from construct import construct
from test_construct import synthetic
from verify_construct import validate


def test(n, es, x, stats, word=None, cost=None):
    assert es == sorted(es)
    bound = word.count('3') if word is not None else len(es)
    ans = construct(n, es, word, stats, root=x)
    r = validate(n, es, ans, bound)
    if cost is not None:
        assert r == cost
    region = {x}
    for e in es:
        if x in e:
            region.update(e)
    for e, c in zip(es, ans, strict=True):
        assert c != '3' or region.isdisjoint(e)
    return r


def force(label, x, n, f, stats, cost=None):
    es = sorted(f)
    word = ''.join(str(f[e]) for e in es)
    s = Counter()
    r = test(n, es, x, s, word, cost)
    assert s[label] >= 1, (label, x, s)
    print('Planted', label, 'order', n, 'cost', r)
    stats.update(s)


def switches(stats):
    force('six-cycle attempt', 1, *synthetic(
        [5,5],[2,0],centers=[(3,6),(4,7)],marks=[1]),stats)
    force('double switch attempt', 1, *synthetic(
        [7,7],[2,0],centers=[(3,10)],marks=[1,8]),stats)
    force('restricted 1', 14, *synthetic(
        [7,7],[0,1],centers=[(2,9)]),stats)
    force('flank repair', 1, *synthetic(
        [9,9,9,9],[2,0,0,0],links=[(9,18),(23,27)],
        centers=[(3,12),(4,14),(5,20),(6,13)],marks=[1]),stats)
    n, f = synthetic([7,7],[0,2],centers=[(3,9)])
    x, = (v for u,v in f if u == 2 and v > 14)
    f[x,n] = 2
    force('root filling', x, n+1, f, stats)
    # The two types interchange at a center. Also exercise a tied
    # switch to Z when the original pendant color was Y.
    from test_joint import turn_example
    n,f = turn_example()
    force('root center turn',5,n,f,stats,2)
    force('root mark tie',5,n,{e:(0,2,1,3)[c] for e,c in f.items()},stats,2)
    # A two-port row with a root two steps from one of the ports.
    n, f = synthetic([5,5],[0,0],links=[(0,5),(2,6),(3,9),(4,7)])
    x, = (v for u,v in f if u == 1 and v >= 10)
    f[x,n] = 1
    f[n,n+1] = 2
    force('two ports', n, n+2, f, stats)
    for n in (1,2,99):
        test(n, [(i,i+1) for i in range(n-1)], n-1, stats, cost=0)
    try:
        construct(4, list(combinations(range(4),2)), root=0)
    except ValueError as exc:
        assert 'root' in str(exc)
    else:
        raise AssertionError('Accepted a vertex of degree three')


def gaps(stats):
    count = 0
    for n in range(5,12,2):
        for k in range(2,6):
            for indices in combinations(range(2,n-1),k):
                if indices[0] != 2 or indices[-1] != n-2:
                    continue
                if any(j > i+2 for i,j in zip(indices,indices[1:])):
                    continue
                for mates in permutations(range(5),k):
                    links = list(zip(indices,[n+b for b in mates]))
                    if any(i+1 == j and (b-a)%5 in (1,4)
                           for (i,a),(j,b) in zip(links,links[1:])):
                        continue
                    vs, f = synthetic([n,5],[0,0],links=links)
                    x = n+5
                    assert f[0,x] == 0
                    f[x,vs] = 2
                    es = sorted(f)
                    initial = ''.join(str(f[e]) for e in es)
                    test(vs+1,es,x,stats,initial)
                    count += 1
    assert count == 560 and stats['special gap'] == count
    assert sum(v for l,v in stats.items() if l.startswith('gap table ')) == 60
    print('Planted gaps', count, 'including 60 requiring a local improvement.', flush=True)


def local_swaps(stats):
    """Exercise each of the gap table rows with actual outside components.

    Test both possible pendant colors. Bypass the preliminary triangle
    contraction so that even chorded cases reach this table.
    """
    from gaps import base, matchings, read_table
    from rooted import Root
    from rotate import Better, Family, graph, edge, proper
    count = 0
    for row in read_table():
        w = row['word']
        n = len(w)
        loose = [i for i in range(1,n+5) if sum(i in e for e in base(w)) == 2]
        for chords in matchings(loose,n):
            right = [list(e) for e in chords if e[0] >= n]
            if right != ([row['chord']] if row['chord'] else []):
                continue
            if any(i in e for e in chords for i in row['switched']):
                continue
            for B in (1,2):
                links = [(i,n+int(t)) for i,t in enumerate(w) if t != '-']
                size, f = synthetic([n,5],[0,0],links+chords)
                outer = {i:j for i,j in f if i < n+5 and j >= n+5}
                x = outer[0]
                f[x,size] = 3-B
                leaf = x,size+1
                f[leaf] = B
                if len(row['switched']) == 2:
                    u,v = row['switched']
                    f[edge(outer[u],outer[v])] = B
                g = graph(range(size+2), f)
                a = Family(g,{size+1},f)
                try:
                    Root(a,x,leaf,stats).improve(0,0,1)
                except Better as result:
                    assert result.reason == 'gap table '+w
                    paint = result.f
                else:
                    raise AssertionError('Missing improvement')
                assert paint.keys() == f.keys() and proper(g, paint)
                assert list(paint.values()).count(3) <= 1
                assert paint[0,x] == B*row['root']
                assert {i for i,j in outer.items() if i and paint[i,j] == B} == set(row['switched'])
                order = base(w)+[tuple(e) for e in right]
                digits = ''.join(str((0,B,3-B,3).index(paint[edge(*e)])) for e in order)
                assert digits == row['colors']
                del paint[leaf]
                es = sorted(paint)
                test(size+1,es,x,stats,''.join(str(paint[e]) for e in es))
                count += 1
    assert count == 48
    print('Local reductions with external paths', count, flush=True)


def small(stats):
    import networkx as nx
    from test_boundary import edges, witnesses
    count = Counter()

    def challenge(h):
        es = edges(h)
        n = len(h)
        k, words = witnesses(n, es, first=True)
        word = next(iter(words.values()))
        for x in sorted(h):
            if h.degree(x) < 3:
                test(n, es, x, stats)
                test(n, es, x, stats, word, k)
                count[k] += 1

    for g in nx.graph_atlas_g():
        if len(g) and nx.is_connected(g) and max(dict(g.degree()).values()) <= 3:
            challenge(g)
    print('Atlas, blank and minimum inputs per root', sorted(count.items()), flush=True)
    for n in range(10,15,2):
        count.clear()
        rows = Path(f'results/c{n}.g6').read_bytes().splitlines()
        costs = Path(f'results/c{n}.min').read_text().splitlines()
        for raw, word in zip(rows, costs, strict=True):
            if word != 'UNSAT' and '3' not in word:
                continue
            m, es = read_graph(raw)
            assert m == n
            g = nx.Graph(es)
            for u in range(n):
                h = g.copy()
                h.remove_node(u)
                if nx.is_connected(h):
                    challenge(nx.convert_node_labels_to_integers(h))
            for k in (1, 2):
                for batch in combinations(es,k):
                    h = g.copy()
                    h.remove_edges_from(batch)
                    if nx.is_connected(h):
                        challenge(h)
        print('Order', n, 'connected deletions, blank and minimum inputs per root',
              sorted(count.items()), flush=True)


def halves(stats, limit):
    from verify_bridge import sides
    for n in range(5,limit+1,2):
        counts = Counter()
        size = ((3*n-1)//2+3)//4
        with Path(f'results/h{n}.col').open('rb') as data:
            for es in sides(n):
                buf = data.read(size)
                assert len(buf) == size
                word = ''.join(str(buf[i//4] >> (2*(i%4)) & 3) for i in range(len(es)))
                k = word.count('3')
                test(n, es, 0, stats, word, k)
                test(n, es, 0, stats)
                counts[k] += 1
            assert not data.read(1)
        print('Sides', n, 'blank and minimum inputs per occurrence', sorted(counts.items()), flush=True)


def large(stats):
    import networkx as nx
    from test_boundary import edges
    rng = Random(171110907)
    count = 0
    for m, reps in ((32,75),(64,40),(128,15),(256,8),(512,3)):
        for _ in range(reps):
            g = nx.random_regular_graph(3,m,seed=rng)
            while not nx.is_connected(g):
                g = nx.random_regular_graph(3,m,seed=rng)
            e = rng.choice(edges(g))
            g.remove_edge(*e)
            g.add_edges_from((v,m) for v in e)
            test(m+1,edges(g),m,stats)
            count += 1
    for m in (2,3,4,8,16,32):
        g = nx.Graph()
        for i in range(m):
            file = 'tietze' if i%2 else 'petersen'
            n, es = read_graph(Path(f'proofs/{file}.g6').read_bytes().strip())
            omit = rng.choice(es)
            start = len(g)
            g.add_edges_from((start+u,start+v) for u,v in es if (u,v) != omit)
            if i:
                g.add_edge(tail, start+omit[0])
            else:
                head = start+omit[0]
            tail = start+omit[1]
            assert len(g) == n+start
        for x in (head, tail):
            assert test(len(g),edges(g),x,stats) >= m
            count += 1
    print('Larger rooted tests', count, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--full', action='store_true')
    ap.add_argument('--limit', type=int, default=15, choices=range(5,20,2))
    args = ap.parse_args()
    stats = Counter()
    switches(stats)
    gaps(stats)
    local_swaps(stats)
    if args.full:
        small(stats)
        halves(stats, args.limit)
        large(stats)
    print('Root tests passed. Moves', sorted(stats.items()))
