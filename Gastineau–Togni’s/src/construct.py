"""Construct a (1,1,1,3) packing without a SAT solver or an optimality oracle.

With no starting colors, begin with all edges uncolored. Given a proper
partial coloring, the result uses at most its number of holes. This need
not attain resistance unless the starting coloring is already minimum.
"""
import argparse
from collections import Counter
import sys

from choose import neighborhood, select
from reductions import Frame, dense, exception, triangle
from rotate import HOLE, edge, graph, greedy, proper, stabilize


def pack(g, f, stats, root=None):
    """Iterate smaller graphs and lift in reverse order."""
    # Preserve the padding through reductions. There is no need to
    # recolor distant leaf edges when a local contraction is made.
    originals = tuple(f)
    first = max(g) + 1
    leaves = set()
    for p in g:
        for _ in range(3-len(g[p])):
            z = first + len(leaves)
            f[p, z] = HOLE
            leaves.add(z)
    fresh = first + len(leaves)
    g = graph([*g, *range(first, fresh)], f)
    frames = []
    while True:
        assert proper(g, f)
        greedy(g, f)
        assert all(c != HOLE for e,c in f.items() if not leaves.isdisjoint(e))
        if HOLE not in f.values():
            break
        if (iso := exception(g)) is not None:
            if not frames:
                stats['Petersen' if len(g) == 10 else 'Tietze'] += 1
                return None
            # An expansion of P would itself be T and would have been
            # recognized one iteration earlier. A two-port contraction
            # leaves a degree-two vertex.
            f = frames.pop().lift_tietze(iso)
            stats['Tietze expansion'] += 1
            break

        tri = triangle(g)
        if tri is not None:
            frame = Frame(*tri)
            stats['triangle'] += 1
            if root in frame.zone:
                stats['triangle at root'] += 1
                root = None
        else:
            if root is None:
                a = stabilize(g, leaves, f, stats)
                fixed, pairs = select(a, stats)
            else:
                from rooted import choose_rooted
                a, fixed, pairs = choose_rooted(g, leaves, f, stats, root)
            paint = a.f.copy()
            for i, j in pairs:
                patch = dense(a, i, j, stats)
                if isinstance(patch, Frame):
                    frame = patch
                    stats['two ports'] += 1
                    f = a.f
                    break
                paint.update(patch)
            else:
                for u, v in fixed.values():
                    a.prepare(paint, u, v, (a.color(u)+1) % 3)
                f = paint
                break
        frames.append(frame)
        g, f = frame.project(g, f)
        if frame.patch is not None:
            # One edge at the new degree-two vertex keeps color X.
            # Give the extra leaf a different ordinary color.
            f[frame.t, fresh] = 1
            g = graph([*g, fresh], f)
            leaves.add(fresh)
            fresh += 1
    while frames:
        f = frames.pop().lift(f)
    assert {e for e in f if leaves.isdisjoint(e)} == set(originals)
    return {e: f[e] for e in originals}


def construct(n, edges, initial=None, stats=None, *, root=None):
    """Vertices 0..n-1, simple connected graph, maximum degree three.

    initial and the return value use lexicographic increasing-pair order.
    Input 3 means uncolored, output 3 means special. None as the result
    means one of the two exceptional graphs. If root is supplied it must
    have degree at most two. Special endpoints then avoid its closed neighborhood.
    """
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    if stats is None:
        stats = Counter()
    if n < 1:
        raise ValueError('Require a nonempty connected graph.')
    es = sorted((min(x, y), max(x, y)) for x, y in edges)
    if len(es) != len(set(es)) or any(not (0 <= x < y < n) for x, y in es):
        raise ValueError('Require simple edges on the specified vertices.')
    g = graph(range(n), es)
    seen, todo = {0}, [0]
    while todo:
        for q in g[todo.pop()]:
            if q not in seen:
                todo.append(q)
                seen.add(q)
    if len(seen) != n or max(map(len, g.values())) > 3:
        raise ValueError('Require a connected subcubic graph.')
    if initial is None:
        initial = '3' * len(es)
    start = dict(zip(es, map(int, initial), strict=True))
    if not proper(g, start):
        raise ValueError('The input is not a proper partial coloring.')
    budget = sum(t == HOLE for t in start.values())
    if root is not None and (root not in g or len(g[root]) > 2):
        raise ValueError('Require a root of degree at most two.')
    if root is not None and len(g[root]) == 1:
        y, = g[root]
        pend = edge(root, y)
        del start[pend]
        sub = graph((p for p in g if p != root), start)
        f = pack(sub, start, stats)
        f[pend] = min({0,1,2}.difference(f[edge(y,p)] for p in sub[y]))
        stats['pendant root'] += 1
    else:
        f = pack(g, start, stats, root)
    if f is None:
        return None
    assert set(f) == set(es) and proper(g, f)
    assert sum(t == HOLE for t in f.values()) <= budget
    used = set()
    for e, c in f.items():
        if c == HOLE:
            assert all(len(g[x]) == 3 for x in e)
            zone = neighborhood(g, e)
            assert root not in zone and used.isdisjoint(zone)
            used.update(zone)
    return ''.join(str(f[e]) for e in es)


def graph6(record):
    """Parse one ASCII graph6 record, including the long order forms."""
    data = [ord(c)-63 for c in record.removeprefix('>>graph6<<')]
    if not data or any(x < 0 or x >= 64 for x in data):
        raise ValueError('Invalid graph6 data.')
    if data[0] != 63:
        n, pos = data[0], 1
    else:
        if len(data) < 4:
            raise ValueError('Truncated graph6 order.')
        pos = 8 if data[1] == 63 else 4
        if len(data) < pos:
            raise ValueError('Truncated graph6 order.')
        n = 0
        for k in data[pos//4:pos]:
            n = 64*n+k
    if len(data) != pos+(n*(n-1)//2+5)//6:
        raise ValueError('Invalid graph6 length.')
    es = []
    for v in range(n):
        for u in range(v):
            k = v*(v-1)//2 + u
            if data[pos+k//6] & (32 >> (k % 6)):
                es.append((u, v))
    return n, sorted(es)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('file', type=argparse.FileType('r', encoding='ascii'),
                    help='graph6 file, one graph per line, or - for stdin')
    ap.add_argument('--stats', action='store_true', help='write move counts to stderr')
    ap.add_argument('--root', type=int, help='avoid all endpoints at distance 0 or 1 from this vertex')
    args = ap.parse_args()
    counts = Counter()
    for line in args.file:
        fields = line.strip().split()
        if not fields or fields == ['>>graph6<<']:
            continue
        if len(fields) > 2:
            raise ValueError('Use graph6 followed by at most one input color string.')
        ans = construct(*graph6(fields[0]), *fields[1:], stats=counts, root=args.root)
        print(fields[0], ans if ans is not None else 'UNSAT')
    if args.stats:
        for key, total in sorted(counts.items()):
            print(key, total, file=sys.stderr)
