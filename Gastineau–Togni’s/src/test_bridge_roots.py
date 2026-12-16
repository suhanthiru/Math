"""Independently check the simultaneous bridge corollaries by edge deletion.

The seven extremal graphs on 24 vertices and every cut subset in them
are always checked. With --full use all cubic graphs through 18 as well.
"""
import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path

from bridge_roots import bridges, convert
from check_unsat import read_graph
from extremal import FILE, components
from verify_construct import validate

CERT = Path('proofs/bridge_roots24.tsv')


def distances(n, es):
    a = [[0 if i == j else n for j in range(n)] for i in range(n)]
    for i,j in es:
        a[i][j] = a[j][i] = 1
    for k,r in enumerate(a):
        for v in a:
            a0 = v[k]
            if a0 < n:
                for j,t in enumerate(r):
                    if a0+t < v[j]:
                        v[j] = a0+t
    assert all(max(v) < n for v in a)
    return a


def check(n, es, word, info, count, *, selected=None, named=None):
    dist, cut = info
    cost = validate(n,es,word)
    if count is not None:
        assert cost == count
    special = [e for e,a in zip(es,word,strict=True) if a == '3']
    ends = set(x for p in special for x in p)
    gap = [min((dist[x][y] for y in ends),default=n) for x in range(n)]
    for a,b in cut:
        assert min(gap[a],gap[b]) >= 1
    if selected is None:
        assert all(gap[v] >= 2 for v in named)
        return
    assert selected in cut
    for p, block in cut.items():
        assert max(gap[x] for x in p) >= 2
        if p == selected:
            assert min(gap[x] for x in p) >= 2
        for e,d in combinations(special,2):
            if (e[0] in block) != (d[0] in block):
                assert min(dist[u][v] for u in e for v in d) >= (5 if p == selected else 4)


def deleted(n, es):
    out = {}
    for e in es:
        split = components(n,set(es)-{e})
        if len(split)>1:
            assert len(split) == 2
            out[e] = set(split[0])
    adj = [set() for _ in range(n)]
    for u,v in es:
        adj[u].add(v)
        adj[v].add(u)
    assert bridges(adj) == set(out)
    return out


def preserved(n,es,word,info,*,selected=None,named=None):
    cut = info[1]
    out = convert(n,es,word,cut=cut,roots=named,specified=selected,keep_colors=True)
    check(n,es,out,info,word.count('3'),selected=selected,named=named)
    assert all(c == d for e,c,d in zip(es,word,out,strict=True) if e in cut)
    return out


def all_assignments(n, es, word, info):
    count = 0
    for size in range(1,len(info[1])+1):
        for sub in combinations(info[1],size):
            keep = set(es)-set(sub)
            deg = Counter(x for p in keep for x in p)
            opts = [[v for v in vs if deg[v] <= 2] for vs in components(n,keep)]
            assert len(opts) == size+1 and all(opts)
            cut = (info[0],{e:info[1][e] for e in sub})
            for chosen in product(*opts):
                result = convert(n,es,word,cut=sub,roots=chosen)
                check(n,es,result,cut,word.count('3'),named=chosen)
                preserved(n,es,word,cut,named=chosen)
                count += 1
    return count


def extremes(rebuild):
    records = ['row\tu\tv\tcolors\tretained']
    total = 0
    for row in FILE.read_bytes().splitlines()[1:]:
        i,raw,c = row.split()
        n,es = read_graph(raw)
        info = distances(n,es),deleted(n,es)
        assert n == 24 and validate(n,es,c.decode()) == 4
        for p in info[1]:
            for start in (None,c.decode()):
                result = convert(n,es,start,specified=p[::-1])
                check(n,es,result,info,4 if start else None,selected=p)
            kept = preserved(n,es,c.decode(),info,selected=p)
            records.append(f'{int(i)}\t{p[0]}\t{p[1]}\t{result}\t{kept}')
        total += all_assignments(n,es,c.decode(),info)
    data = ('\n'.join(records)+'\n').encode('ascii')
    if rebuild:
        CERT.write_bytes(data)
    assert CERT.read_bytes() == data
    print('Order-24 extremes:',len(records)-1,'specified bridges,',total,
          'assignments over all nonempty bridge subsets.')


def catalog():
    total = Counter()
    for k in range(4,19,2):
        lines = Path(f'results/c{k}.g6').read_bytes().splitlines()
        words = Path(f'results/c{k}.min').read_text().splitlines()
        for raw,word in zip(lines,words,strict=True):
            n,es = read_graph(raw)
            assert n == k
            cuts = deleted(n,es)
            if cuts:
                assert word != 'UNSAT'
                total['graphs'] += 1
                total['bridges'] += len(cuts)
                info = distances(n,es),cuts
                for p in cuts:
                    preserved(n,es,word,info,selected=p)
                    for start in (None,word):
                        ans = convert(n,es[::-1],start,specified=p)
                        check(n,es,ans,info,word.count('3') if start else None,selected=p)
        print('Through',k,sorted(total.items()),flush=True)
    assert total == {'graphs':1655,'bridges':1739}


def small():
    for n,es in [(2,[(0,1)]), (5,[(0,1),(0,2),(0,3),(2,4)]),
                 (4,[(0,1),(0,2),(1,2),(2,3)])]:
        info = distances(n,es),deleted(n,es)
        for p in info[1]:
            check(n,es,convert(n,es,specified=p),info,0,selected=p)
        all_assignments(n,es,convert(n,es),info)
    es = [(0,1),(0,2),(1,2),(2,3)]
    for kwargs in [dict(specified=(0,1)),dict(specified=(2,2)),dict(cut=[]),dict(cut=[(0,1)]),
                   dict(roots=[0,1]),dict(roots=[17]),dict(roots=[],specified=(2,3))]:
        try:
            convert(4,es,**kwargs)
        except ValueError:
            continue
        raise AssertionError(kwargs)
    # A chain beyond the Python recursion limit with a vertex at either
    # end deficient even before deleting the cut.
    n = 1100
    path = [(i,i+1) for i in range(n-1)]
    assert validate(n,path,convert(n,path)) == 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full',action='store_true')
    ap.add_argument('--regenerate',action='store_true')
    args = ap.parse_args()
    small()
    extremes(args.regenerate)
    if args.full:
        catalog()
    print('Simultaneous bridge checks with and without preserved colors passed.')
