"""An optimal-size conversion with simultaneous clearance at bridges.

Run on graph6 records optionally followed by a proper partial coloring.
With no starting coloring the conversion starts all blank. An optimal
input gives an optimal output. With --keep-colors supply a minimum
partial coloring and all bridge colors will be retained.
"""
import argparse
from collections import Counter
import sys

from boundary import fix_edges
from construct import construct, graph6
from rotate import edge, graph, proper

ORDINARY = frozenset(range(3))


def bridges(adj):
    """Iterative depth-first search on a simple undirected connected graph."""
    parent, first, low = {}, {0:0}, {0:0}
    tasks, cut = [(0, iter(adj[0]))], set()
    while tasks:
        v, neighbors = tasks[-1]
        w = next(neighbors, None)
        if w is None:
            tasks.pop()
            if v:
                u = parent[v]
                if low[v] > first[u]:
                    cut.add(edge(u,v))
                low[u] = min(low[u],low[v])
        elif w not in first:
            parent[w] = v
            first[w] = low[w] = len(first)
            tasks.append((w,iter(adj[w])))
        elif w != parent.get(v):
            low[v] = min(low[v],first[w])
    if len(first) != len(adj):
        raise ValueError('Require a connected graph.')
    return cut


def partition(n, es, cut):
    small = graph(range(n),set(es)-cut)
    owner, blocks = {}, []
    for x in range(n):
        if x in owner:
            continue
        group = [x]
        owner[x] = len(blocks)
        for v in group:
            for w in small[v]:
                if w not in owner:
                    owner[w] = len(blocks)
                    group.append(w)
        blocks.append(sorted(group))
    links = [[] for _ in blocks]
    for u,v in sorted(cut):
        links[owner[u]].append((u,v))
        links[owner[v]].append((v,u))
    assert len(blocks) == len(cut)+1
    return small,owner,blocks,links


def checked_pair(u,v):
    if u == v:
        raise ValueError('Loops are not allowed.')
    return edge(u,v)


def convert(n, edges, initial=None, *, specified=None, cut=None, roots=None, stats=None,
            keep_colors=False):
    """Protect all incidences of a nonempty set of bridges.

    Without roots, obtain the extra step on both ends of the specified
    bridge (default first cut edge) and on one end of every other cut
    edge. Alternatively, give an explicit set of roots, at most one per
    component after deleting cut, and of degree at most two there.
    Cut defaults to all bridges. Vertices are numbered from zero and
    colors are in sorted undirected edge order, as in construct().
    Set keep_colors=True to retain all colors on the given set of bridges.
    This option assumes a minimum starting word. Optimality is not tested.
    """
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    if stats is None:
        stats = Counter()
    es = sorted(checked_pair(*p) for p in edges)
    if n < 1 or len(set(es)) != len(es) or any(not 0 <= u < v < n for u,v in es):
        raise ValueError('Require a finite nonempty simple graph.')
    full = graph(range(n), es)
    if max(map(len,full.values())) > 3:
        raise ValueError('Maximum degree exceeds three.')
    if initial is None:
        if keep_colors:
            raise ValueError('To retain colors supply a minimum partial coloring.')
        initial = '3' * len(es)
    word = dict(zip(es,map(int,initial),strict=True))
    if not proper(full,word) or not set(word.values()) <= set(range(4)):
        raise ValueError('Require a proper partial coloring.')
    all_cut = bridges(full)
    subset = all_cut if cut is None else {checked_pair(*p) for p in cut}
    if not subset or not subset <= all_cut:
        raise ValueError('Supply a nonempty set of bridges.')
    if roots is not None and specified is not None:
        raise ValueError('Supply either named roots or a specified bridge.')
    focus = min(subset) if specified is None else checked_pair(*specified)
    if focus not in subset:
        raise ValueError('The specified edge must be in the cut set.')
    g,owner,blocks,border = partition(n,es,subset)
    named = {}
    if roots is not None:
        for v in roots:
            if v not in g or len(g[v]) > 2 or owner[v] in named:
                raise ValueError('Name at most one deficient vertex per component.')
            named[owner[v]] = v
    else:
        named[owner[focus[0]]] = focus[0]
    # In each child choose the endpoint toward the parent.
    order = [owner[focus[0]]]
    parent = {order[0]:None}
    for k in order:
        for u,v in border[k]:
            p = edge(u,v)
            if p == parent[k]:
                continue
            child = owner[v]
            assert child not in parent
            parent[child] = p
            order.append(child)
            if roots is None:
                named[child] = v
    assert len(order) == len(blocks)
    if keep_colors:
        start = ''.join(str(word[e]) for e in es)
        return fix_edges(n,es,start,subset,stats,roots=named.values())

    # Carry ordinary colors along the tree, using the same permutation
    # on all edges of a component.
    result = {}
    for k in order:
        vs = blocks[k]
        idx = {x:i for i,x in enumerate(vs)}
        inside = sorted((x,y) for x in vs for y in g[x] if x < y)
        graph_edges = [(idx[x],idx[y]) for x,y in inside]
        start = ''.join(str(word[p]) for p in inside)
        root = idx[named[k]] if k in named else None
        c = construct(len(vs),graph_edges,start,stats,root=root)
        assert c is not None
        paint = dict(zip(inside,map(int,c),strict=True))
        avail = {x:set(ORDINARY).difference(paint[edge(x,y)] for y in g[x]) for x in vs}
        assigned = {}
        for u,v in border[k]:
            a = min(avail[u])
            avail[u].remove(a)
            assigned[edge(u,v)] = a
        perm = [0,1,2,3]
        if parent[k] is not None:
            a,b = assigned[parent[k]],result[parent[k]]
            perm[a],perm[b] = perm[b],perm[a]
        result.update((p,perm[a]) for p,a in paint.items())
        for u,v in border[k]:
            p = edge(u,v)
            if p == parent[k]:
                assert result[p] == perm[assigned[p]]
                continue
            result[p] = perm[assigned[p]]
    assert set(result) == set(word) and proper(full,result)
    special = {x for p,a in result.items() if a == 3 for x in p}
    assert all(special.isdisjoint(p) for p in subset)
    assert all(v not in special and special.isdisjoint(full[v]) for v in named.values())
    ans = ''.join(str(result[p]) for p in es)
    assert ans.count('3') <= sum(word[p] == 3 for p in word.keys()-subset)
    return ans


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',type=argparse.FileType('r',encoding='ascii'))
    parser.add_argument('--bridge',nargs=2,type=int,metavar=('U','V'))
    parser.add_argument('--keep-colors',action='store_true')
    parser.add_argument('--stats',action='store_true')
    args = parser.parse_args()
    stats = Counter()
    for line in args.file:
        rec = line.split()
        if not rec or rec == ['>>graph6<<']:
            continue
        if len(rec) > 2:
            raise ValueError('Expected graph6 with at most one partial coloring.')
        print(rec[0],convert(*graph6(rec[0]),*rec[1:],specified=args.bridge,
                             stats=stats,keep_colors=args.keep_colors))
    if args.stats:
        print(stats,file=sys.stderr)
