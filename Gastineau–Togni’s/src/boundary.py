"""Convert a MINIMUM partial coloring while preserving all boundary colors.

Use preserve(n, edges, word, missing). The colors of word are in sorted
edge order. missing[v] specifies exactly 3-degree(v) distinct ordinary
colors absent at v in the input. The same colors will be absent in the
output. If omitted, these sets are selected deterministically. The
optional root names a vertex of degree at most two. No defect will meet
its closed neighborhood. The minimum assumption is a precondition. Use
construct.py for general inputs.
"""
from collections import Counter

from choose import select
from reductions import Frame, dense, exception
from rooted import Root, restricted
from rotate import Better, COLORS, Family, HOLE, X, Y, Z, edge, graph, potential, proper
from verify_construct import validate


def project_triangle(a, stats, root):
    """Contract an interacting triangle or one carrying the protected mark."""
    for ring in a.cycle:
        if len(ring) != 3:
            continue
        if root in ring:
            # Temporarily change this leaf twice, then restore it. The
            # old spoke at y returns in the second new type. Project one
            # duplicate as a defect, keeping the pinned copy first.
            x, y, z = root, a.next[root], a.prev[root]
            assert a.mark.intersection(ring) == {x} and a.color(x) == Z
            out = [(u, a.spoke[u]) for u in (x,y,z)]
            assert len({q for _,q in out}) == 3
            ff = a.turn(x,y,X,None).turn(x,y,Y,None).turn(x,y,Z,None).f
            assert [ff[edge(*p)] for p in out[:2]] == [Z,Y]
            assert ff[edge(*out[2])] in (Z,Y)
            stats['root triangle'] += 1
            return Frame([x,y,z], out), ff
        for p in ring:
            if p not in a.shared and p not in a.link:
                continue
            assert a.mark.isdisjoint(ring)
            out = [(u, a.spoke[u]) for u in ring]
            assert len({y for x, y in out}) == 3
            ff = a.f.copy()
            b, t = next(a.offers(p))
            a.prepare(ff, p, a.next[p], b)
            a.accept(ff, p, b, t)
            assert proper(a.g, ff)
            assert len({ff[edge(x, y)] for x, y in out}) == 2
            stats['triangle link' if p in a.link else 'triangle center'] += 1
            return Frame(ring, out), ff
        stats['isolated triangle'] += 1
    return None


def run(g, f, leaves, stats, root=None, leaf=None):
    """Return the solution on the padded graph. Iterate reductions."""
    fresh, frames = max(g)+1, []
    while HOLE in f.values():
        assert proper(g, f)
        if (iso := exception(g)) is not None:
            if not frames:
                return None
            assert len(g) == 12
            f = frames.pop().lift_tietze(iso)
            stats['Tietze expansion'] += 1
            break

        # The spacing and transfer tests are consequences of unrestricted
        # minimality. We also allow a rank tie that puts x on a cycle.
        try:
            a = Family(g, leaves, f)
            a.adjacent_rules()
            action = project_triangle(a, stats, root)
            if action is None:
                a.spacing()
                a.ranking(stats, keep_marks=True)
                a.transfer(stats)
                if root is not None and root not in a.mark:
                    changed = restricted(a,root,leaf)
                    if changed is not None:
                        assert potential(g,changed) == potential(g,f)
                        f = changed
                        stats['root center turn'] += 1
                        continue
        except Better as change:
            if change.reason not in ('promote link', 'five-edge promotion'):
                raise ValueError('The given coloring was not minimum.') from change
            assert potential(g,change.f) < potential(g,f)
            f = change.f
            stats[change.reason] += 1
            continue

        if action is not None:
            frame, f = action
            if root in frame.zone:
                # The contracted root still carries its leaf. Avoidance
                # of this mark protects the entire original triangle.
                root = None
        else:
            stats['lower marks'] += sum(a.color(p) != X for p in a.mark)
            mask = None if root is None else Root(a,root,leaf,stats)
            fixed, pairs = select(a, stats, mask)
            ff = a.f.copy()
            for i, j in pairs:
                patch = dense(a, i, j, stats)
                if isinstance(patch, Frame):
                    frame = patch
                    stats['two ports'] += 1
                    break
                ff.update(patch)
            else:
                for u, v in fixed.values():
                    a.prepare(ff, u, v, (a.color(u)+1) % 3)
                f = ff
                break

        frames.append(frame)
        g, f = frame.project(g, f)
        if frame.patch is not None:
            # One X and one blank were projected at the new vertex.
            f[frame.t, fresh] = 1
            g = graph([*g, fresh], f)
            leaves.add(fresh)
            fresh += 1
    while frames:
        f = frames.pop().lift(f)
    return f


def preserve(n, edges, word, missing=None, stats=None, *, root=None):
    """For a connected simple subcubic input. Return None on P or T."""
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    if stats is None:
        stats = Counter()
    es = sorted(edge(*e) for e in edges)
    assert n >= 1 and all(0 <= x < y < n for x,y in es)
    f = dict(zip(es, map(int, word), strict=True))
    g = graph(range(n), es)
    assert len(es) == len(f) and proper(g, f)
    todo, seen = [0], {0}
    while todo:
        for y in g[todo.pop()]:
            if y not in seen:
                todo.append(y)
                seen.add(y)
    assert len(seen) == n
    starts = list(f.values()).count(HOLE)
    leaves, pins = set(), {}
    for v in range(n):
        k = 3-len(g[v])
        free = COLORS.difference(f[edge(v, w)] for w in g[v])
        need = sorted(free)[:k] if missing is None else sorted(missing[v])
        assert k == len(need) == len(set(need)) and free.issuperset(need)
        for c in need:
            p = n+len(leaves)
            leaves.add(p)
            pins[v, p] = c
    f.update(pins)
    g = graph(range(n+len(leaves)), f)
    perm = [X,Y,Z,HOLE]
    leaf = None
    if root is not None:
        if root not in range(n) or len([p for p in g[root] if p in leaves]) == 0:
            raise ValueError('The root must be a vertex of degree at most two.')
        leaf = next(p for p in pins if p[0] == root)
        c = pins[leaf]
        perm[c],perm[Z] = Z,c
    start = {e:perm[c] for e,c in f.items()}
    ans = run(g,start,leaves,stats,root,leaf)
    if ans is None:
        assert not pins
        return None
    ans = {e:perm[c] for e,c in ans.items()}
    if root is not None:
        banned = {root, *g[root]}
        assert all(banned.isdisjoint(e) for e,c in ans.items() if c == HOLE)
    assert proper(g, ans) and set(ans) == set(f)
    assert all(ans[e] == c for e,c in pins.items())
    result = ''.join(str(ans[e]) for e in es)
    assert validate(n, es, result, starts) == starts
    return result


def fix_edges(n, edges, word, fixed, stats=None, *, roots=()):
    """Preserve fixed edges and protect their endpoints, under two promises.

    The input is a minimum partial coloring and deleting fixed leaves its
    unrestricted resistance unchanged. Neither promise is checked here.
    Edge pairs can be supplied in either orientation. Words always use
    sorted undirected edge order. Empty fixed sets are allowed.
    Optionally protect at most one vertex per component of the deletion.
    These named vertices must have degree at most two after the deletion.
    """
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    es = sorted(edge(*e) for e in edges)
    pins = {edge(*e) for e in fixed}
    roots = set(roots)
    if not roots.issubset(range(n)):
        raise ValueError('Unknown root.')
    if not pins:
        if len(roots) > 1:
            raise ValueError('Name at most one vertex in the input component.')
        return preserve(n,es,word,stats=stats,root=next(iter(roots),None))
    f = dict(zip(es, map(int, word), strict=True))
    assert n >= 1 and len(es) == len(f) and pins <= f.keys()
    assert all(0 <= x < y < n for x,y in es)
    g = graph(range(n), es)
    assert proper(g, f) and all(f[e] in COLORS for e in pins)
    assert all(len(row) <= 3 for row in g.values())
    h = graph(range(n), f.keys() - pins)
    result = {e:f[e] for e in pins}
    touched = {x for e in pins for x in e}
    seen = set()
    for root in range(n):
        if root in seen:
            continue
        todo, block = [root], []
        seen.add(root)
        while todo:
            v = todo.pop()
            block.append(v)
            for y in h[v]:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        assert not touched.isdisjoint(block)
        block.sort()
        idx = {v:i for i,v in enumerate(block)}
        internal = sorted((v,y) for v in block for y in h[v] if v < y)
        small = [(idx[v],idx[y]) for v,y in internal]
        missing = []
        for v in block:
            keep = {f[edge(v,y)] for y in g[v] if edge(v,y) in pins}
            absent = COLORS.difference(f[edge(v,y)] for y in g[v])
            missing.append(sorted(keep) + sorted(absent)[:3-len(g[v])])
        start = ''.join(str(f[e]) for e in internal)
        named = roots.intersection(block)
        if len(named) > 1:
            raise ValueError('Name at most one vertex per remaining component.')
        chosen = idx[named.pop()] if named else None
        part = preserve(len(block),small,start,missing,stats,root=chosen)
        assert part is not None
        result.update(zip(internal, map(int,part), strict=True))
    final = ''.join(str(result[e]) for e in es)
    assert all(result[e] == f[e] for e in pins)
    banned = touched | roots | {y for v in roots for y in g[v]}
    assert all(banned.isdisjoint(e) for e in es if result[e] == HOLE)
    assert validate(n, es, final) == list(f.values()).count(HOLE)
    return final
