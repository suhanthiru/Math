#!/usr/bin/env python3
"""Build a T8 map on the entire O--A interval and all nine pins.

The two numerical parameters are multiplier m and output count z for
ABDGH at P12. The test checks the constructed map at every pin and on
every induced interval edge. This is a local construction.
"""
import argparse
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from oa_check import interval, expanded, star, L, R, PARTIES, check, pin
from t8_query import Map

def weights(m, z):
    if not (type(m) is int and type(z) is int and m >= 1 and m <= 3*z <= 2*m):
        raise ValueError('require integer m >= 1 and m <= 3*z <= 2*m')
    a, b, c = 3*min(z, m-z)-m, max(m-2*z, 0), max(2*z-m, 0)
    check(min(a, b, c) >= 0 and 2*a+3*(b+c) == m and a+b+2*c == z, 'decomposition')
    return a, b, c

def triple(raw):
    check(type(raw) is int and 0 <= raw < 1 << 150, 'triple bit range')
    row = []
    for _, cap in R:
        row.append((raw & ((1 << (3*cap))-1)).bit_count())
        raw >>= 3*cap
    check(not raw, 'unused triple bits')
    return tuple(row)

def maps():
    iv = interval()
    obj = json.loads(gzip.decompress((HERE.parent/'certificates/T8_OA.json.gz').read_bytes()))
    g = Map()
    low, high = obj['triple']
    return {x: (g.doubled(x), triple(y), triple(z))
            for x, y, z in zip(iv, low, high, strict=True)}

def build(generators, m, z):
    a, b, c = weights(m, z)
    return {x: tuple(a*u+b*v+c*w for u,v,w in zip(*rows, strict=True))
            for x, rows in generators.items()}

def distance(u, v):
    return sum(abs(i-j) for i,j in zip(u,v,strict=True))

def verify(table, m, z):
    check(sorted(table) == interval(), 'interval')
    terminal = [(pin(L,t,1),tuple(m*cap*int(t in support) for support,cap in R))
                for t in PARTIES]
    for i,(x,y) in enumerate(terminal):
        for u,v in terminal[:i]:
            check(distance(y,v) <= m*(x^u).bit_count(), 'terminal pair')
    for x, y in table.items():
        check(all(type(r) is int and 0 <= r <= m*cap
                  for r,(_,cap) in zip(y,R,strict=True)), 'count range')
        u = expanded(x)
        for p, q in terminal:
            check(distance(q,y) <= m*(u^p).bit_count(), 'pin')
        bits = x
        while bits:
            d = bits & -bits
            bits -= d
            if x^d in table:
                check(distance(y,table[x^d]) <= m*L[d.bit_length()-1][1], 'edge')
    for s,r in [('0210',z), ('0120',m-z)]:
        check(table[star(s)] == tuple({'ABCDEFGH':2*m,'ACEG':m-r,'ABDGH':r}.get(t,0)
                                      for t,_ in R), 'forced P counts')
    return True

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('m', type=int, help='positive integer multiplier')
    p.add_argument('z', type=int, help='integer count between m/3 and 2m/3 inclusive')
    p.add_argument('--table', action='store_true', help='include all 648 rows in JSON')
    args = p.parse_args()
    m, z = args.m, args.z
    try:
        copies = weights(m,z)
    except ValueError as exc:
        p.error(str(exc))
    table = build(maps(),m,z)
    verify(table,m,z)
    out = {'domain':'O-A interval with all pins','m':m,'z':z,
           'generator_counts':dict(zip(('2,1','3,1','3,2'),copies,strict=True)),
           'P12_P21_distance':distance(table[star('0210')],table[star('0120')]),
           'verified_rows':len(table)}
    if args.table:
        out['columns'] = [s for s,_ in R]
        out['rows_by_left_mask'] = table
    print(json.dumps(out,separators=(',',':')))

if __name__ == '__main__':
    main()
