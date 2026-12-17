#!/usr/bin/env python3
"""Check unscaled maps on unions of T8 pin intervals with a common endpoint.

For each terminal, take the union over all other terminals, always
excluding the pair A,O. All nine pins must be respected. Edges suffice
because one may orient the splits away from the common endpoint, then
pass through the coordinatewise minimum without leaving the union.
"""
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'code'))
from pin_check import interval
from verify_t8 import PARTIES, PINS, L, R, pin, check

def domain(i, skip=True):
    return sorted(set().union(*(interval(i, j) for j in range(9)
        if j != i and (not skip or {i, j} != {0, 8}))))

weights = {w: sum(1 << j for j, (_, v) in enumerate(L) if v == w)
           for _, w in L}
terminals = [(p, pin(R, t, 1)) for p, t in zip(PINS, PARTIES, strict=True)]

def weight(difference):
    return sum(w * (mask & difference).bit_count() for w, mask in weights.items())

def verify_partial(words, values):
    check(type(values) is list and len(values) == len(words), 'row count')
    table = {}
    omitted = set()
    for x, y in zip(words, values, strict=True):
        check(type(y) is int and -1 <= y < 1 << 50, 'unit label')
        if y == -1:
            omitted.add(x)
            continue
        table[x] = y
        for a, b in terminals:
            check((y ^ b).bit_count() <= weight(a ^ x), 'pin bound')
    check(not omitted.intersection(PINS), 'omitted terminal')
    edge_count = 0
    for x,y in table.items():
        z = x
        while z:
            b = z & -z
            z ^= b
            other = table.get(x ^ b)
            if other is not None:
                check((y ^ other).bit_count() <= L[b.bit_length()-1][1], 'edge')
                edge_count += 1
    # A path in the original domain can enter an omitted component and
    # return to the retained words. Check all possible entry/exit pairs.
    unseen = omitted.copy()
    extra = 0
    while unseen:
        boundary = set()
        todo = [unseen.pop()]
        while todo:
            x = todo.pop()
            for j in range(len(L)):
                z = x ^ (1 << j)
                if z in unseen:
                    unseen.remove(z)
                    todo.append(z)
                elif z in table:
                    boundary.add(z)
        while boundary:
            x = boundary.pop()
            for y in boundary:
                check((table[x]^table[y]).bit_count() <= weight(x^y), 'boundary pair')
                extra += 1
    return omitted, edge_count, extra

def verify(path):
    tables = json.loads(gzip.decompress(path.read_bytes()))
    check(sorted(tables) == sorted(PARTIES), 'anchors')
    total = 0
    edges = 0
    for i, t in enumerate(PARTIES):
        words = domain(i)
        missing, k, extra = verify_partial(words, tables[t])
        check(not missing and extra == 0, 'complete maps required')
        total += len(words)
        edges += k
        print(t, len(words), 'words,', k, 'edges')
    print('Nine unions of intervals,', total, 'rows,', edges, 'edges')

if __name__ == '__main__':
    verify(ROOT / 'certificates/T8_anchors.json.gz')
