#!/usr/bin/env python3
"""Check a sharp obstruction size and attainable endpoints on the O--A interval.

The 19 single-scale maps have pairwise disjoint omission sets. Hence any
18 words lie together in the domain of one map. The two scale-three maps
realize opposite endpoints of the three-cycle bound on this interval.
This verifier uses raw bit strings and every ambient distance.
"""
from itertools import combinations
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from verify_t8 import L, R, PARTIES, WORDS, legal, check, pin

def interval():
    mask = sum(1 << j for j, (s, _) in enumerate(L) if 'A' in s)
    check(mask.bit_count() == 11, 'number of free axes')
    pending = mask
    words = []
    while True:
        if legal(pending):
            words.append(pending)
        if not pending:
            break
        pending = (pending - 1) & mask
    check(len(words) == 648, 'number of legal interval words')
    return sorted(words)

def star(name):
    active = set()
    for s, k in zip(('ABDFH', 'ABEGH', 'ACDGH', 'ACEFH'), map(int, name), strict=True):
        if k:
            active.add(s)
        if k == 2 and s != 'ABDFH':
            active.add(s[:-1])
    return sum(1 << i for i, (s, _) in enumerate(L) if s in active)

def expanded(x):
    u = j = 0
    for i, (_, w) in enumerate(L):
        if (x >> i) & 1:
            u |= ((1 << w) - 1) << j
        j += w
    return u

def verify(path):
    obj = json.loads(gzip.decompress(path.read_bytes()))
    words = interval()
    unit = [expanded(x) for x in words]
    check(len(set(unit)) == len(words), 'faithful input expansion')
    def test(values, m):
        check(type(values) is list and len(values) == len(unit), 'number of images')
        data = [(pin(L, t, 1), pin(R, t, m)) for t in PARTIES]
        for x, y in zip(unit, values, strict=True):
            check(type(y) is int and (-1 if m == 1 else 0) <= y < 1 << (50 * m), 'image')
            if y >= 0:
                data.append((x, y))
        for (x, y), (z, w) in combinations(data, 2):
            check((y ^ w).bit_count() <= m * (x ^ z).bit_count(), 'ambient distance')
        return len(data) * (len(data) - 1) // 2
    cores = {star(name) for name in WORDS.split()}
    check(len(cores) == 19 and cores <= set(words), '19-word core')
    check(len(obj['single']) == 19, 'number of scale-one maps')
    used = set()
    total = 0
    sizes = []
    for values in obj['single']:
        total += test(values, 1)
        missing = {x for x, y in zip(words, values, strict=True) if y < 0}
        check(len(missing & cores) == 1, 'one core omission')
        check(used.isdisjoint(missing), 'disjoint omission sets')
        used |= missing
        sizes.append(len(missing))
    print('Verified 19 partial maps on 648 words. Disjoint omission counts', sizes)
    print('Every subset of at most 18 interval words therefore extends to all nine pins.')
    j = words.index(star('0210'))
    h = next(i for i, (s, _) in enumerate(R) if s == 'ABDGH')
    check(R[h][1] == 1, 'target unit block')
    low = 3 * sum(w for s, w in R[:h])
    check(len(obj['triple']) == 2, 'number of scale-three maps')
    for count, values in enumerate(obj['triple'], 1):
        total += test(values, 3)
        check(((values[j] >> low) & 7).bit_count() == count, 'attained endpoint')
    print('Both endpoint ratios 1/3 and 2/3 attained at multiplier 3.')
    print('Checked', total, 'ambient pair constraints including the pins.')

if __name__ == '__main__':
    verify(ROOT / 'certificates/T8_OA.json.gz')
