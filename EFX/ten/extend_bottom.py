"""Extend a four-agent EFX0 allocation by one or more ordered blocks.

The input is a JSON object with 'values' (four complete rows), 'bundles'
(four lists of zero-based good numbers), and optionally 'blocks' (lists of
at most four additional goods, in order). If blocks are omitted, all goods
outside the given bundles form one block. Values may be integers, decimal
numbers or strings such as "17/3". No solver is used.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from math import lcm
import gzip, json, sys

HERE = Path(__file__).resolve().parent
N = tuple(range(4))
CYCLES = tuple(p for n in range(2, 5) for p in permutations(N, n) if min(p) == p[0])
ORDERS = tuple(permutations(N))

def require(condition, what):
    if not condition:
        raise ValueError(what)

@lru_cache(maxsize=1)
def candidates():
    path = HERE / 'corollaries' / 'bottom4.json.gz'
    d = json.loads(gzip.decompress(path.read_bytes()))
    require(d['bottom'] == 4, 'wrong bottom-block file')
    return tuple(tuple(map(int, w[1])) for w in d['lines'] if w[0] == 'M')

def totals(v, x):
    return [[sum(v[i][g] for g in b) for b in x] for i in N]

def check(v, x):
    u = totals(v, x)
    require(all(u[i][i] >= u[i][j] - v[i][g]
                for i in N for j in N for g in x[j]), 'failed EFX0 deletion')
    return tuple(u[i][i] for i in N)

def step(v, x, block):
    require(len(block) <= 4, 'at most four new goods per block')
    require(all(v[i][g] >= v[i][h] for i in N for b in x for g in b for h in block),
            'every new good must be weakly below every old good for every agent')
    original = check(v, x)
    cycles = 0
    while True:
        t = totals(v, x)
        p = next((p for p in CYCLES if all(t[i][j] > t[i][i] for i, j in
                                           zip(p, p[1:] + p[:1]))), None)
        if p is None:
            break
        before = x.copy()
        for i, j in zip(p, p[1:] + p[:1]):
            x[i] = before[j]
        cycles += 1
    order = next(p for p in ORDERS if all(t[i][i] >= t[i][j]
                        for r, i in enumerate(p) for j in p[:r]))
    # Positions r in order index the abstract agents. Token r is currently
    # held by order[r]. Sort real goods ahead of any zero padding in ties.
    extras = sorted(block, key=lambda g: -v[order[0]][g])
    for index, w in enumerate(candidates()):
        recipients = [order[w[4+h]] for h in range(len(extras))]
        owners = [order[w[r]] for r in N]
        for i in N:
            a = [0]*4
            for p,b in zip(owners,order):
                a[p] = t[i][b]
            for p,g in zip(recipients,extras):
                a[p] += v[i][g]
            if a[i] < t[i][i] or any(a[i] + v[i][g] < a[p]
                                      for p,g in zip(recipients,extras)):
                break
        else:
            y = [[] for _ in N]
            for p,b in zip(owners,order):
                y[p] = x[b].copy()
            for p,g in zip(recipients,extras):
                y[p].append(g)
            final = check(v, y)
            require(all(final[i] >= original[i] for i in N), 'loss of utility')
            return y, dict(rotations=cycles, order=order, index=index, word=''.join(map(str,w)))
    raise RuntimeError('no extension found in the certified list')

def extend(values, bundles, blocks=None, trace=None):
    require(len(values) == len(bundles) == 4, 'expected four agents')
    m = len(values[0])
    require(all(len(r) == m for r in values), 'inconsistent row lengths')
    require(all(type(z) in (int, str, Fraction) for r in values for z in r),
            'use exact values, with strings for decimals when calling from Python')
    v = [[Fraction(z) for z in r] for r in values]
    require(all(z >= 0 for r in v for z in r), 'negative value')
    # Positive row scaling keeps all comparisons exact and makes long
    # searches much cheaper than repeated Fraction operations.
    for i in N:
        scale = lcm(*(a.denominator for a in v[i]))
        v[i] = [int(a*scale) for a in v[i]]
    x = [list(b) for b in bundles]
    used = sum(x, [])
    if blocks is None:
        blocks = [sorted(set(range(m)) - set(used))]
    blocks = [list(b) for b in blocks]
    indices = used + sum(blocks, [])
    require(all(type(g) is int for g in indices) and sorted(indices) == list(range(m)),
            'bundles and blocks must partition the goods')
    before = check(v, x)
    for block in blocks:
        if block:
            x, info = step(v, x, block)
            if trace is not None:
                trace.append(info)
    after = check(v, x)
    require(sorted(sum(x, [])) == list(range(m)) and
            all(a >= b for a, b in zip(after, before)), 'invalid output')
    return x

if __name__ == '__main__':
    trace = []
    request = json.load(sys.stdin, parse_float=Fraction)
    result = extend(**request, trace=trace)
    print(json.dumps(dict(bundles=result, steps=trace)))
