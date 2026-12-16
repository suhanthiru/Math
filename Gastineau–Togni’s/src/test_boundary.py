"""Check the boundary theorem by enumerating feasible color sets.

For each input, enumerate unrestricted minimum partial three-edge-colorings,
including those with defects at deficient vertices. For each possible set
of reserved colors keep one such witness. Check the conversion for every
set by independent walks in the line graph. No SAT solver is involved.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from pathlib import Path

from audit_local import skeleton, ports
from boundary import preserve
from check_unsat import read_graph
from verify_construct import validate


def witnesses(n, es, *, first=False, joint=False):
    """In joint mode, record all possible protected roots for each pattern."""
    adj = [[] for _ in range(n)]
    for i, (x,y) in enumerate(es):
        adj[x].append(i)
        adj[y].append(i)
    need = [3-len(row) for row in adj]
    colors = [-1]*len(es)
    free = [7]*n
    sols, valid = {}, {}
    if joint:
        assert not first
        near = [{x} for x in range(n)]
        for x,y in es:
            near[x].add(y)
            near[y].add(x)
        roots = {x for x,k in enumerate(need) if k}
    nodes = range(n)
    rows = [list(combinations([i for i in range(3) if (bits>>i)&1],k))
            for bits in range(8) for k in range(4)]

    def search(blank, rest):
        if first and sols:
            return
        if not rest:
            assert blank == 0
            if joint:
                blocked = set()
                for (x,y), c in zip(es,colors,strict=True):
                    if c == 3:
                        if need[x] or need[y] or not blocked.isdisjoint(near[x] | near[y]):
                            possible = set()
                            break
                        blocked.update(near[x],near[y])
                else:
                    possible = roots-blocked
            for signature in product(*(rows[4*free[v]+need[v]] for v in nodes)):
                if joint:
                    valid.setdefault(signature,set()).update(possible)
                if signature not in sols:
                    sols[signature] = ''.join(map(str,colors))
                    if first:
                        return
            return
        if len(rest) < blank:
            return
        _,i = min(((free[es[j][0]] & free[es[j][1]]).bit_count(),j) for j in rest)
        x,y = es[i]
        untried = rest - {i}
        available = free[x] & free[y]
        if len(rest) > blank:
            for a in range(3):
                b = 1<<a
                if b & available:
                    colors[i] = a
                    free[x] ^= b
                    free[y] ^= b
                    search(blank,untried)
                    free[x] ^= b
                    free[y] ^= b
        if blank:
            colors[i] = 3
            search(blank-1,untried)

    for k in range(len(es)+1):
        search(k,set(range(len(es))))
        if sols:
            if joint:
                return k,sols,valid,roots
            return k,sols
    raise AssertionError


def test(n, es, counts, stats):
    es = sorted(es)
    k, sols = witnesses(n, es)
    for signature, word in sols.items():
        final = preserve(n, es, word, signature, stats)
        assert validate(n, es, final) == k
        free = [set(range(3)) for _ in range(n)]
        for (x, y), c in zip(es, map(int,final), strict=True):
            if c < 3:
                free[x].remove(c)
                free[y].remove(c)
        for v,b in enumerate(signature):
            if b:
                assert set(b) == free[v]
    counts[k, 'graphs'] += 1
    counts[k, 'patterns'] += len(sols)


def edges(g):
    return sorted(tuple(sorted(e)) for e in g.edges())


def atlas(stats, test=test):
    import networkx as nx
    c = Counter()
    for g in nx.graph_atlas_g():
        if g.order() and nx.is_connected(g) and max(dict(g.degree()).values()) <= 3:
            test(g.order(), edges(g), c, stats)
    print('Subcubic atlas', sorted(c.items()), flush=True)


def deleted(limit,stats, test=test):
    import networkx as nx
    # Try every deletion of one vertex, one edge or two edges on
    # each non-three-edge-colorable cubic input through the limit.
    for n in range(10, limit+1, 2):
        c = Counter()
        records = Path(f'results/c{n}.g6').read_bytes().splitlines()
        costs = Path(f'results/c{n}.min').read_text().splitlines()
        for raw, cost in zip(records, costs, strict=True):
            if cost != 'UNSAT' and '3' not in cost:
                continue
            v, es = read_graph(raw)
            assert v == n
            g = nx.Graph(es)
            for u in range(n):
                h = g.copy()
                h.remove_node(u)
                if nx.is_connected(h):
                    test(n-1, edges(nx.convert_node_labels_to_integers(h)), c, stats)
            for k in (1, 2):
                for batch in combinations(es,k):
                    h = g.copy()
                    h.remove_edges_from(batch)
                    if nx.is_connected(h):
                        test(n, edges(h), c, stats)
        print('Connected deletions from order',n, sorted(c.items()), flush=True)


def triangle(center,stats):
    # A triangle with a K4 minus an edge attached at two of its vertices.
    # A subdivided K4 forms a second branch, attached either directly
    # or via a new degree-two vertex. Two odd sides force the two blanks.
    f = {(0,1): 3, (0,2): 1, (1,2): 2, (1,3): 0, (2,4): 0,
         (3,5): 1, (3,6): 2, (4,5): 2, (4,6): 1, (5,6): 0}
    a,b = (1,0) if center else (0,1)
    f.update({(7,8): 3, (8,10): b, (10,11): 2, (9,11): b, (7,9): 2,
              (8,11): a, (9,10): a})
    if center:
        f.update({(0,12): 0, (7,12): 1})
    else:
        f[0,7] = 0
    n = 12+center
    ans = preserve(n, sorted(f), ''.join(str(f[e]) for e in sorted(f)), stats=stats)
    assert validate(n,sorted(f),ans) == 2


def two_ports(stats):
    # Both resulting cubic graphs have resistance two. An ordinary
    # coloring of the open pair would extend to P or T by parity.
    for n,m,w in [(5,5,'0-142'),(5,7,'02513')]:
        vs = n+m
        a,b = sorted(ports(vs,skeleton(n,m,w)))
        f = {}
        for off,length in ((0,n),(n,m)):
            for i in range(length):
                e = tuple(sorted((off+i,off+(i+1)%length)))
                f[e] = 3 if i == length-1 else 1+i%2
        f.update({e:0 for e in skeleton(n,m,w) if e not in f})
        s,t,u,v = range(vs,vs+4)
        f.update({(a,s):0,(b,t):0,(s,u):1,(s,v):2,(t,u):2,(t,v):1,(u,v):0})
        word = ''.join(str(f[e]) for e in sorted(f))
        ans = preserve(vs+4, sorted(f), word, stats=stats)
        assert validate(vs+4,sorted(f),ans) == 2


def quick(stats):
    triangle(False,stats)
    triangle(True,stats)
    two_ports(stats)
    for key in ('triangle link','triangle center','two ports'):
        assert stats[key] >= 1
    for name in ('petersen','tietze'):
        n, es = read_graph(Path(f'proofs/{name}.g6').read_bytes().strip())
        k, values = witnesses(n,es)
        assert k == 2 and len(values) == 1
        assert preserve(n,es,next(iter(values.values())),stats=stats) is None
    for removed in [0,1,2,5,11]:
        es2 = [(x-(x>removed),y-(y>removed)) for x,y in es if removed not in (x,y)]
        test(n-1, es2, Counter(),stats)
    print('Targeted reductions, exceptions and five vertex deletions passed.',flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--full', action='store_true')
    ap.add_argument('--limit', type=int, default=12)
    args = ap.parse_args()
    stats = Counter()
    quick(stats)
    if args.full:
        atlas(stats)
        deleted(args.limit, stats)
    print('Moves', sorted(stats.items()))
