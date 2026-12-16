"""Reproduce the construction census and tests with prescribed partial colors."""
from argparse import ArgumentParser
from collections import Counter
from itertools import chain
import json
from pathlib import Path
from random import Random

from audit_local import T, expand, skeleton, ports, chords
from check_unsat import read_graph
from choose import select
from construct import construct, graph6
from reductions import dense, Frame
from rotate import Family, X, Y, Z, HOLE, edge, graph
from verify_construct import validate, identify


def catalog(stats):
    for n in range(4, 19, 2):
        out = []
        for record in Path(f'results/c{n}.g6').read_text().splitlines():
            v, es = graph6(record)
            assert (v, es) == read_graph(record.encode())
            ans = construct(v, es, stats=stats)
            out.append(ans if ans is not None else 'UNSAT')
        Path(f'results/c{n}.pack').write_bytes(('\n'.join(out)+'\n').encode('ascii'))
        print(n, len(out), 'cubic inputs processed', flush=True)


def test(n, f, stats, exceptional=False):
    es = sorted(f)
    init = ''.join(str(f[e]) for e in es)
    ans = construct(n, es, init, stats)
    if exceptional:
        assert ans is None
        return identify(n, es)
    return validate(n, es, ans, init.count('3'))


def cycles(sizes, types):
    f = {}
    offset = 0
    for n, a in zip(sizes, types, strict=True):
        b, c = sorted({X,Y,Z}-{a})
        for i in range(n):
            f[edge(offset+i,offset+(i+1)%n)] = (b,c)[i%2] if i+1 < n else HOLE
        offset += n
    return f


def synthetic(sizes, types, links=(), centers=(), marks=()):
    f = cycles(sizes, types)
    hue = list(chain.from_iterable([a]*n for n,a in zip(sizes,types)))
    vs = set(range(sum(sizes))) - set(marks)
    z = len(hue)
    for x,y in links:
        assert hue[x] == hue[y]
        f[edge(x,y)] = hue[x]
        vs.remove(x)
        vs.remove(y)
    for group in centers:
        assert len({hue[x] for x in group}) == len(group)
        for x in group:
            vs.remove(x)
            f[x,z] = hue[x]
        z += 1
    for x in sorted(vs):
        f[x,z] = hue[x]
        z += 1
    return z, f


def planted(stats):
    examples = [
        ('mutual repair', synthetic([9,9,5,5], [X,X,Y,Y],
            [(0,9),(4,13)], [(2,20),(11,25)])),
        ('forbidden edge', synthetic([7,7], [X,Y], centers=[(1,8),(2,9)])),
        ('whole run', synthetic([5,5], [X,Y], centers=[(i,5+i) for i in range(5)])),
        ('fixed center', synthetic([7,7,7], [X,Y,Z], centers=[(3,8,15)], marks=[1])),
        ('five-edge attempt', synthetic([7,7,7], [X,Y,Y], centers=[(1,8),(2,15)])),
        ('dense to sparse', synthetic([5,9], [X,X], [(0,5),(2,8),(4,11)])),
        ('marked choice', synthetic([7], [X], marks=[1])),
        ('active choice', synthetic([7,9], [X,X], [(0,7),(3,10)])),
        ('transfer attempt', synthetic([7,7,7], [Y,X,X], centers=[(1,10),(2,15)], marks=[8])),
        ('two marks test', synthetic([7], [X], marks=[1,3])),
        ('consecutive centers test', synthetic([7,7,7], [X,Y,Z], centers=[(1,8),(2,15)])),
        ('consecutive links test', synthetic([7,7,7], [X,X,X], [(1,8),(2,15)])),
        ('near links test', synthetic([7,7,7], [X,X,X], [(1,8),(3,15)])),
        ('triple test', synthetic([7,7,7], [X,Y,Z], centers=[(1,8,15),(2,9)])),
    ]
    for label,(n,f) in examples:
        s = Counter()
        k = test(n, f, s)
        if not label.endswith('test'):
            assert s[label] > 0, (label, s)
        print('planted',label,'result',k,'moves',sorted((r,t) for r,t in s.items() if t))
        stats.update(s)


def polygons(stats):
    """Force every oriented local word and actual chord set with given holes.
    A separate old leaf at each port makes the non-link spoke neutral.
    Direct tests exercise the table even when a triangle could be removed.
    """
    total, kind = 0, Counter()
    for line in Path('proofs/words.txt').read_text().splitlines():
        n,m,w = line.split()
        n,m = int(n),int(m)
        base = skeleton(n,m,w)
        for extra in chords(n,ports(n+m,base)):
            es = base + list(extra)
            free = ports(n+m,es)
            vs = n+m+len(free)
            f = cycles([n,m], [X,X])
            f.update({e: X for e in es if e not in f})
            f.update({(x,n+m+j): X for j,x in enumerate(free)})
            if (w == '02413' or not free) and vs in (10,12):
                # Query the graph problem first. An exceptional orientation
                # has no legal patch and needs independent identification.
                ans = construct(vs, sorted(f))
                if ans is None:
                    kind[identify(vs,sorted(f))] += 1
                    total += 1
                    continue
            test(vs, f, stats)
            g = graph(range(vs), f)
            padded = f.copy()
            for i in range(len(free)):
                for j in range(2):
                    padded[n+m+i,vs+2*i+j] = j+1
            leaves = set(range(vs,vs+2*len(free)))
            a = Family(graph(range(vs+len(leaves)), padded),leaves,padded)
            fixed, pairs = select(a, Counter())
            assert not fixed and pairs == [(0,1)]
            patch = dense(a, 0, 1, Counter())
            if isinstance(patch, Frame):
                h, partial = patch.project(g, f)
                assert len(h) == 3 and len(partial) == 2
                for perm in ((0,1),(1,0),(0,2),(2,0),(1,2),(2,1)):
                    c = patch.lift(dict(zip(sorted(partial),perm)))
                    assert set(c) == set(f)
                    validate(vs, sorted(f), ''.join(str(c[e]) for e in sorted(f)), 2)
                kind['reduce'] += 1
            else:
                assert set(patch) == set(es)
                c = {**f, **patch}
                k = validate(vs, sorted(f), ''.join(str(c[e]) for e in sorted(f)), 2)
                kind['ordinary' if k==0 else 'pack'] += 1
            total += 1
    assert total == 578
    print('oriented dense tests',total, sorted(kind.items()))


def starting_colors(stats):
    rng = Random(20261215)
    total = 0
    for n in range(4, 17, 2):
        lines = Path(f'results/c{n}.g6').read_bytes().splitlines()
        for rec in rng.sample(lines,min(len(lines),250)):
            v, es = read_graph(rec)
            # Remove edges outside a spanning tree. Use an independent
            # greedy program with random ordering and colors.
            reached, tree = {0}, set()
            while len(reached) < v:
                e = rng.choice([e for e in es if len(reached.intersection(e)) == 1])
                reached.update(e)
                tree.add(e)
            for _ in range(4):
                rng.shuffle(es)
                f, slots = {}, [set(range(3)) for _ in range(n)]
                for e in es:
                    if e not in tree and rng.random() < .27:
                        continue
                    u, w = e
                    choice = sorted(slots[u] & slots[w])
                    if choice and rng.random() < .85:
                        t = rng.choice(choice)
                        f[e] = t
                        slots[u].remove(t)
                        slots[w].remove(t)
                    else:
                        f[e] = HOLE
                ex = rec in (b'IkL?k?bBO',b'K[DH?UO?IA_q') and len(f)==len(es)
                test(n,f,stats,ex)
                total += 1
    print('random partial inputs on connected subgraphs',total)
    for i in range(12):
        test(14, {e:HOLE for e in expand(T,i)}, stats)
    for label,r in json.loads(Path('proofs/switches.json').read_text()).items():
        f = {tuple(e): int(c) for e,c in zip(r['edges'],r['colors'],strict=True) if max(e) < r['n']}
        k = test(r['n'], f, stats)
        assert k == r['objective'][0]
        print('minimum seed',label,'preserved size',k)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--catalog', action='store_true', help='also regenerate the cubic packing files')
    args = ap.parse_args()
    stats = Counter()
    assert construct(1, []) == ''
    for n in (2,3,4,63,97,511):
        test(n, {(i,i+1): HOLE for i in range(n-1)}, stats)
    planted(stats)
    polygons(stats)
    starting_colors(stats)
    if args.catalog:
        catalog(stats)
    print('Moves including tests with prescribed colors')
    for k,v in sorted(stats.items()):
        print(k,v)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    main()
