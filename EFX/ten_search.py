"""Exact ten-good search. See search/README.md for the scope, proof and commands."""
import argparse
from itertools import permutations, product
import json
from math import lcm
from pathlib import Path
from random import Random
from time import perf_counter

I, G = range(4), range(10)
FULL = (1 << 10) - 1
ORDERINGS = tuple(permutations(I))
ITEMS = [tuple(g for g in G if x & (1 << g)) for x in range(FULL + 1)]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def partitions(remaining=FULL, partial=()):
    """Choose the bundle containing the lowest unused item first."""
    if len(partial) == 3:
        yield partial + (remaining,)
        return
    low = remaining & -remaining
    tail = remaining - low
    sub = tail
    while True:
        rest = tail - sub
        if rest.bit_count() >= 3 - len(partial):
            yield from partitions(rest, partial + (low + sub,))
        if not sub:
            break
        sub = (sub - 1) & tail


def oracle(values, parts, batch):
    """Enumerate all EFX allocations up to a batch limit on strictly positive input."""
    tables = []
    for row in values:
        total = [sum(row[g] for g in goods) for goods in ITEMS]
        trim = [total[b] - min((row[g] for g in goods), default=0)
                for b, goods in enumerate(ITEMS)]
        tables.append((total, trim))
    result = []
    for a, b, c, d in parts:
        eligible = []
        used = 0
        for total, trim in tables:
            bound = max(trim[a], trim[b], trim[c], trim[d])
            ok = ((total[a] >= bound) | ((total[b] >= bound) << 1)
                  | ((total[c] >= bound) << 2) | ((total[d] >= bound) << 3))
            if not ok:
                break
            eligible.append(ok)
            used |= ok
        if used != 15 or len(eligible) != 4:
            continue
        x, y, z, w = eligible
        part = a, b, c, d
        for p, q, r, s in ORDERINGS:
            if x & (1 << p) and y & (1 << q) and z & (1 << r) and w & (1 << s):
                result.append((part[p], part[q], part[r], part[s]))
                if len(result) == batch:
                    return result
    return result


def encode(masks):
    return ''.join(str(next(i for i in I if masks[i] & (1 << g))) for g in G)


def decode(owners):
    require(len(owners) == 10 and all(c in '0123' for c in owners), 'bad ownership')
    return tuple(sum(1 << g for g in G if int(owners[g]) == i) for i in I)


def literal_efx(values, owners):
    """Deliberately independent of bit masks, partition generation and max/trimming."""
    bundles = [[] for i in I]
    for g, i in enumerate(owners):
        bundles[int(i)].append(g)
    for i, row in enumerate(values):
        own = sum(row[g] for g in bundles[i])
        for j, goods in enumerate(bundles):
            if j != i:
                for removed in goods:
                    if own < sum(row[g] for g in goods if g != removed):
                        return False
    return True


def exhaust(values):
    count = 0
    for owners in product(I, repeat=10):
        require(not literal_efx(values, owners), f'oracle missed EFX allocation {owners}')
        count += 1
    require(count == 4 ** 10, 'enumeration count')
    return count


def domain_check(values):
    require(len(values) == 4 and all(len(r) == 10 for r in values), 'wrong size')
    require(all(type(x) is int and x > 0 for row in values for x in row), 'nonpositive')
    require(all(r[0] > max(r[1:]) for r in values[:2]), 'shared favorite')
    require(values[0] == sorted(values[0], reverse=True), 'ranking')


class Search:
    def __init__(self, timeout):
        import z3
        self.z3 = z3
        s = self.s = z3.SolverFor('QF_LRA')
        s.set(timeout=timeout)
        self.v = [[z3.Real(f'v{i}_{g}') for g in G] for i in I]
        for row in self.v:
            s.add(*(x >= 1 for x in row))
        for row in self.v[:2]:
            s.add(*(row[0] >= x + 1 for x in row[1:]))
        row = self.v[0]
        s.add(*(a >= b for a, b in zip(row[1:], row[2:])))
        self.terms = {}

    def term(self, i, mask):
        key = i, mask
        if key not in self.terms:
            self.terms[key] = self.z3.Sum([self.v[i][g] for g in ITEMS[mask]])
        return self.terms[key]

    def reject(self, alloc):
        failures = []
        for i in I:
            own = self.term(i, alloc[i]) + 1
            for j in I:
                if i == j or len(ITEMS[alloc[j]]) <= 1:
                    continue
                for g in ITEMS[alloc[j]]:
                    failures.append(self.term(i, alloc[j] ^ (1 << g)) >= own)
        self.s.add(self.z3.Or(failures))

    def values(self):
        model = self.s.model()
        values = []
        for row in self.v:
            ratios = [model.eval(x).as_fraction() for x in row]
            den = lcm(*(x.denominator for x in ratios))
            values.append([int(x * den) for x in ratios])
        return values


def run(args):
    start = perf_counter()
    search = Search(args.timeout)
    parts = list(partitions())
    require(len(parts) == 34105, 'wrong partition count')
    Random(args.seed).shuffle(parts)
    seen = set()
    with args.run.open('x', encoding='utf-8') as out:
        def record(**kw):
            print(json.dumps(kw, separators=(',', ':')), file=out, flush=True)
        record(z3=search.z3.get_version_string(), seed=args.seed, batch=args.batch,
               budget=args.rounds, timeout_ms=args.timeout)
        status = 'budget'
        for k in range(1, args.rounds + 1):
            answer = search.s.check()
            if answer != search.z3.sat:
                status = ('unsat' if answer == search.z3.unsat
                          else 'unknown ' + search.s.reason_unknown())
                break
            values = search.values()
            domain_check(values)
            hits = oracle(values, parts, args.batch)
            if not hits:
                record(survivor=values, checked=exhaust(values))
                status = 'survivor'
                break
            labels = [encode(alloc) for alloc in hits]
            for alloc, owners in zip(hits, labels):
                require(decode(owners) == alloc and owners not in seen, 'bad/duplicate hit')
                require(literal_efx(values, owners), 'failed literal check')
                seen.add(owners)
                search.reject(alloc)
            record(round=k, values=values, blocked=labels)
            if k % 25 == 0:
                print(k, len(seen), round(perf_counter() - start, 2), flush=True)
        record(status=status, blockers=len(seen))
        print(status, len(seen), round(perf_counter() - start, 2))


def replay(path):
    rows = [json.loads(line) for line in path.read_text(encoding='utf-8').splitlines()]
    cfg, end = rows[0], rows[-1]
    require('status' in end, 'incomplete trace')
    seen = set()
    survivors = checks = 0
    for k, row in enumerate(rows[1:-1], 1):
        if 'survivor' in row:
            require(k == len(rows) - 2, 'survivor must end the run')
            values = row['survivor']
            domain_check(values)
            require(row['checked'] == exhaust(values), 'survivor count')
            survivors += 1
            continue
        values = row['values']
        domain_check(values)
        require(row['round'] == k and 0 < len(row['blocked']) <= cfg['batch'], 'batch')
        for prior in seen:
            require(not literal_efx(values, prior), 'failed to reject previous hit')
            checks += 1
        for owners in row['blocked']:
            require(encode(decode(owners)) == owners, 'encoding')
            require(literal_efx(values, owners) and owners not in seen, 'hit')
            seen.add(owners)
    require(len(seen) == end['blockers'], 'wrong blocker count')
    require(survivors == int(end['status'] == 'survivor'), 'bad outcome')
    require(end['status'] != 'budget' or len(rows) == cfg['budget'] + 2, 'short trace')
    if end['status'] == 'unsat':
        proof = Search(0)
        for owners in sorted(seen):
            proof.reject(decode(owners))
        require(proof.s.check() == proof.z3.unsat, 'unsat replay')
    print(f"{len(rows)-2} profiles, {len(seen)} EFX hits, {checks} prior failures, {end['status']}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--run', type=Path)
    mode.add_argument('--replay', type=Path)
    parser.add_argument('--seed', type=int, default=17)
    parser.add_argument('--batch', type=int, default=8)
    parser.add_argument('--rounds', type=int, default=500)
    parser.add_argument('--timeout', type=int, default=15000, help='ms per SMT call')
    args = parser.parse_args()
    require(args.batch > 0 and args.rounds > 0 and args.timeout >= 0, 'bad limits')
    if args.run:
        run(args)
    else:
        replay(args.replay)
