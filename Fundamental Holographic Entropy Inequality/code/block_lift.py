#!/usr/bin/env python3
"""Verify a list of maps from the full merged cube to copies of its legal words.

Each input first folds among equal weights. A local table maps a restriction
of that result into D copies. We test every local pair and every interaction
between blocks. All labels are literal masks. This checker is independent
of the search method and does not use the doubled contraction table.
"""
from itertools import combinations
from functools import lru_cache
from math import prod
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify_t8 import L, PINS, legal, check

FILE = HERE.parent / 'certificates' / 'T8_copies.json'
N = len(L)
W = [w for _, w in L]

def weight(x):
    return sum(w for i,w in enumerate(W) if x >> i & 1)

def restriction(x, ids):
    return sum(((x >> i) & 1) << j for j,i in enumerate(ids))

def expand(x, ids):
    return sum(((x >> j) & 1) << i for j,i in enumerate(ids))

def rules():
    # Each forbidden pattern is specified by the two positions and their value.
    for i,j in combinations(range(N), 2):
        m = (1<<i) | (1<<j)
        for b in (0, 1<<i, 1<<j, m):
            if all((p & m) != b for p in PINS):
                yield m,b,W[i] == W[j]

ALL = list(rules())
EQUAL = [(m,b) for m,b,eq in ALL if eq]

def sizes():
    """Clique counts for the three domains, using only the pin projection."""
    cross = [(1<<N)-1 for _ in W]
    for m,_,_ in ALL:
        for i in range(N):
            if m >> i & 1:
                cross[i] &= ~m
    @lru_cache(None)
    def cliques(mask, unit=False):
        if not mask:
            return 1
        i = mask.bit_length()-1
        rest = mask ^ (1<<i)
        return cliques(rest,unit) + (W[i] if unit else 1)*cliques(rest & cross[i],unit)
    all_axes = (1<<N)-1
    groups = [sum(1<<i for i,w in enumerate(W) if w==a) for a in sorted(set(W))]
    counts = cliques(all_axes), prod(cliques(g) for g in groups), cliques(all_axes,True)
    check(counts == (820608,7096320,16492080), 'clique counts')
    print('Realizable, folded merged, folded primitive unit',counts)

def fold_mask(x):
    """Cancel forbidden disjoint pairs and exchange forbidden nested pairs."""
    check(type(x) is int and 0 <= x < 1<<N, 'merged mask range')
    while True:
        previous = x
        for m,b in EQUAL:
            if x & m == b:
                x ^= m
        if x == previous:
            return x

def load(d, path=FILE):
    data = json.loads(path.read_bytes())
    check(data['left'] == [[s,w] for s,w in L], 'printed support order')
    blocks = []
    for item in data['maps'][str(d)]:
        ids = item['ids']
        check(type(ids) is list and 1 <= len(ids) <= N and
              all(type(i) is int and 0 <= i < N for i in ids), 'axis set')
        n = 1 << len(ids)
        rows = {}
        for row in item['rows']:
            check(type(row) is list and len(row) == d+1 and
                  all(type(r) is int and 0 <= r < n for r in row), 'local masks')
            x, *v = row
            check(x not in rows, 'duplicate mask')
            rows[x] = tuple(v)
        blocks.append((ids,rows))
    check(sorted(i for ids,_ in blocks for i in ids) == list(range(N)), 'partition')
    return blocks

def apply(blocks, x, d):
    u = fold_mask(x)
    ys = [0]*d
    for ids,rows in blocks:
        for j,v in enumerate(rows[restriction(u,ids)]):
            ys[j] |= expand(v,ids)
    return tuple(ys)

def verify(d, path=FILE):
    blocks = load(d,path)
    local_count = ordered = meetings = 0
    pieces = []
    for ids,rows in blocks:
        mask = sum(1<<i for i in ids)
        inside = [(m,b,eq) for m,b,eq in ALL if m & mask == m]
        masks = [expand(u,ids) for u in range(1 << len(ids))]
        mass = [weight(x) for x in masks]
        check(set(rows) == {i for i,x in enumerate(masks) if
              all(x & m != b for m,b,eq in inside if eq)}, 'folded local domain')
        for x,u in rows.items():
            for r in u:
                check(all(masks[r] & m != b for m,b,_ in inside), 'internal compatibility')
            if all(masks[x] & m != b for m,b,_ in inside):
                check(u == (x,)*d, 'diagonal on compatible masks')
            for y,v in rows.items():
                check(sum(mass[h^k] for h,k in zip(u,v,strict=True)) <= d*mass[x^y], 'distance sum')
                ordered += 1
        local_count += len(rows)
        pieces.append((mask,[(masks[x],tuple(masks[h] for h in u)) for x,u in rows.items()]))
    for (s,left),(t,right) in combinations(pieces,2):
        cross = [(m,b,eq) for m,b,eq in ALL if m & s and m & t]
        if not cross:
            continue
        check(all(eq for m,b,eq in cross), 'separated unequal weights')
        for x,u in left:
            for y,v in right:
                if any((x|y) & m == b for m,b,_ in cross):
                    continue
                meetings += 1
                for h,k in zip(u,v,strict=True):
                    check(all((h|k) & m != b for m,b,_ in cross), 'external compatibility')
    for x in PINS:
        check(apply(blocks,x,d) == (x,)*d, 'pin')
    print(d,'copies,',len(blocks),'blocks,',local_count,'local rows,',
          ordered,'ordered distance tests,',meetings,'cross-block inputs')

def lower():
    sizes()
    def mask(names):
        labels = names.split()
        x = sum(1<<i for i,(s,_) in enumerate(L) if s in labels)
        check(x.bit_count() == len(labels), 'test supports')
        return x
    for common,start,end,move,levels,excluded in [
        ('ACDG ACDGH BCDEG','','CDG BCDFG','CDG',[0,3,4],[1,2,5]),
        ('CEGH BCDEG BCEFG','CEG','BDFH ABDFH','BDFH',[0,2,4,5],[3])]:
        a,b = mask(common+' '+start),mask(common+' '+end)
        x = a^mask(move)
        check(legal(a) and legal(b) and not legal(x), 'interval endpoints')
        check(not ((a^x)&(b^x)) and weight(a^x)==1, 'one unit from first endpoint')
        actual = []
        diff = a^b
        s = diff
        while True:
            if legal(a^s):
                actual.append(weight(s))
            if not s:
                break
            s = (s-1) & diff
        check(sorted(actual) == levels, 'attainable distances')
        for d in excluded:
            totals = {0}
            for _ in range(d):
                totals = {z + u for z in totals for u in actual}
            check(d not in totals, 'impossible distance sum')
        print('Interval masses',levels,'exclude copy counts',excluded)

if __name__ == '__main__':
    lower()
    for d in (4,7,9):
        verify(d)
