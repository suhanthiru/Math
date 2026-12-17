"""Glue arbitrary partial three-edge-colorings across an edge cut.

Call glue(n, edges, word, left) with an ordered list of unoriented edges,
a string using 012 for ordinary colors and 3 for blanks, and the vertices
of one shore. Labels on the crossing edges are ignored. The result is a
partial three-edge-coloring. It has the same internal blanks on each shore
and uses at most floor(k/2) crossing blanks. For separated special edges
call construct on the result. That last step can move the blanks.
"""
from collections import Counter


def glue(n, edges, word, left, stats=None):
    if len(edges) != len(word) or set(word)-set("0123"):
        raise ValueError("Invalid color word")
    if stats is None:
        stats = Counter()
    left = set(left)
    if not left <= set(range(n)):
        raise ValueError("Bad shore")
    sides = [int(x not in left) for x in range(n)]
    seen = set()
    cut, labels, paint, ends = [], [], [], []
    rows, used = [[] for _ in range(n)], [0]*n

    def add(x,y,c):
        j = len(paint)
        paint.append(c)
        ends.append((x,y))
        for v in (x,y):
            rows[v].append(j)
            if len(rows[v]) > 3:
                raise ValueError("Degree exceeds three")
            if c != 3:
                if used[v] & (1 << c):
                    raise ValueError("Duplicate ordinary color in one shore")
                used[v] |= 1 << c
        return j

    for i,(x,y) in enumerate(edges):
        if not 0 <= x < n or not 0 <= y < n or x == y:
            raise ValueError("Invalid edge")
        pair = min(x,y),max(x,y)
        if pair in seen:
            raise ValueError("Parallel edges")
        seen.add(pair)
        if sides[x] == sides[y]:
            labels.append(add(x,y,int(word[i])))
        else:
            labels.append(None)
            cut.append((i,x,y) if not sides[x] else (i,y,x))
    extent = len(cut)
    split = []
    tip = {}
    for i,(_,x,y) in enumerate(cut):
        ends_i = []
        for z in (x,y):
            s = len(rows)
            rows.append([])
            used.append(0)
            c = next(c for c in range(3) if not used[z] & (1 << c))
            h = add(z,s,c)
            ends_i.append(h)
            tip[h] = i
        split.append(ends_i)

    def path(i,b):
        """Follow the unique path from this tip. No scan of unrelated edges."""
        e,d = split[i][b],split[i][1-b]
        a = paint[e]
        t = paint[d]
        x = ends[e][0]
        way = [e]
        while True:
            h = next((h for h in rows[x] if paint[h] == t), None)
            if h is None:
                return way,None
            way.append(h)
            if h in tip:
                return way,tip[h]
            x = sum(ends[h])-x
            a,t = t,a

    def change(i,way):
        u,v = split[i]
        pair = paint[u]+paint[v]
        for e in way:
            paint[e] = pair-paint[e]

    before = extent+1
    while True:
        missed = [i for i,(u,v) in enumerate(split) if paint[u] != paint[v]]
        assert len(missed) < before
        before = len(missed)
        if 2*len(missed) <= extent:
            break
        bad = set(missed)
        charges = {}
        improved = False
        for i in missed:
            for b in (0,1):
                way,j = path(i,b)
                if j is None or j in bad:
                    stats['single'] += 1
                    change(i,way)
                    improved = True
                    break
                entry = charges.setdefault(j, ([],[]))
                own,opp = entry[b],entry[1-b]
                for k,other in opp:
                    if k != i:
                        stats['paired'] += 1
                        change(i,way)
                        change(k,other)
                        improved = True
                        break
                if improved:
                    break
                own.append((i,way))
                assert len(own) <= 2 and len(own)+len(opp) <= 2
            if improved:
                break
        if not improved:
            raise AssertionError("No improvement despite a strict majority of mismatches")
    out = [paint[e] if e is not None else 3 for e in labels]
    for (index,x,y),(a,b) in zip(cut,split,strict=True):
        assert x in left and y not in left
        if paint[a] == paint[b]:
            out[index] = paint[a]
    stats['cuts'] += 1
    return ''.join(map(str,out))
