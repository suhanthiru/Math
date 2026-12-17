#!/usr/bin/env python3
"""Verify T8 tables on individual geodesic intervals with the nine pins.

Rows are 50-bit unit words, in increasing numerical input mask order.
The verifier derives each domain directly from pin occurrences. Only the
T8 normal, the nine pins and the certificate are used. Standard library.
"""
from itertools import combinations
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from verify_t8 import PARTIES, PINS, L, R, RULES, pin, check

def interval(i, j):
    ends = [PINS[i], PINS[j]]
    words = [0]
    for k, (ones, zeros) in enumerate(RULES):
        options = {(v >> k) & 1 for v in ends}
        words = [w | (b << k) for w in words for b in options
                 if not ((w & zeros[b]) or (~w & ones[b]))]
    check(set(ends) <= set(words), 'interval endpoints')
    return sorted(words)

def verify_row(i, j, values):
    W = interval(i, j)
    check(type(values) is list and len(W) == len(values), 'interval row count')
    table = dict(zip(W, values, strict=True))
    check(len(table) == len(W), 'distinct interval masks')
    terminals = [(PINS[a], pin(R, t, 1)) for a, t in enumerate(PARTIES)]
    width = sum(w for _, w in R)
    by_weight = {}
    for k, (_, w) in enumerate(L):
        by_weight[w] = by_weight.get(w, 0) | (1 << k)
    def cost(z):
        return sum(w * (z & mask).bit_count() for w, mask in by_weight.items())
    edges = 0
    for x, y in table.items():
        check(type(y) is int and 0 <= y < 1 << width, 'literal unit output bits')
        for a, b in terminals:
            check((b ^ y).bit_count() <= cost(x ^ a), 'pin distance')
        pending = x & (PINS[i] ^ PINS[j])
        while pending:
            bit = pending & -pending
            pending ^= bit
            z = x ^ bit
            if z in table:
                check((y ^ table[z]).bit_count() <= L[bit.bit_length()-1][1],
                      'induced edge distance')
                edges += 1
    return len(table), edges

def verify(path):
    tables = json.loads(gzip.decompress(path.read_bytes()))
    pairs = {PARTIES[i] + PARTIES[j] : (i,j)
             for i,j in combinations(range(len(PARTIES)), 2)}
    del pairs['AO']
    check(set(tables) == set(pairs), 'expected every terminal pair other than AO')
    sizes = {k : verify_row(i, j, tables[k]) for k, (i,j) in pairs.items()}
    print('Verified', len(sizes), 'separate interval maps with all pins.')
    print('Total rows', sum(a for a, _ in sizes.values()),
          'induced edges', sum(b for _, b in sizes.values()))
    return sizes

if __name__ == '__main__':
    verify(ROOT / 'certificates/T8_pins.json.gz')
