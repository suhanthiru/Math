"""Check (default) or generate (--generate) a fully rational grid audit.

Use only n, h_rational, k_rational and the row number from the solver CSV.
No primal, dual, status or residual from a floating-point solve is used.
"""
import argparse
from collections import Counter
import csv
from fractions import Fraction as Q
import gzip
from itertools import zip_longest
import json
from pathlib import Path

from rational_check import require, verify

SOURCE = Path('results/numerical/full_CLARABEL_scaled.csv')
DEST = Path('results/grid.jsonl.gz')


def parameters():
    with SOURCE.open(encoding='utf-8-sig', newline='') as fp:
        for index, row in enumerate(csv.DictReader(fp)):
            require(int(row['index']) == index, 'index mismatch')
            yield int(row['n']), Q(row['h_rational']), Q(row['k_rational'])


def run(generate, dest):
    rows = list(parameters())
    require(len(rows) == 678, 'expected the complete 678-row grid')
    tally, priorities = Counter(), Counter()
    maxbits, edges, ranks = 0, 0, Counter()

    def update(info, record):
        nonlocal maxbits, edges
        tally[info['branch']] += 1
        ranks[info['rank']] += 1
        maxbits = max(maxbits, info['largest_minor_bits'])
        edges += info['weights']
        priorities[record['bits']] += 1

    if generate:
        from rationalize import generate as construct
        with dest.open('wb') as raw, gzip.GzipFile(
                filename='', mode='wb', fileobj=raw, compresslevel=6, mtime=0) as fp:
            for i, (n, h, k) in enumerate(rows):
                if i % 20 == 0 or n >= 15:
                    print('Generating', i, 'of', len(rows), n, h, k, flush=True)
                record, info = construct(n, h, k, verbose=False)
                update(info, record)
                fp.write((json.dumps(record, separators=(',', ':'))+'\n').encode('ascii'))
    else:
        with gzip.open(dest, 'rt', encoding='ascii') as fp:
            for i, (param, line) in enumerate(zip_longest(rows, fp)):
                require(param is not None and line is not None, 'incomplete or extra records')
                if i % 50 == 0:
                    print('Verifying', i, 'of', len(rows), flush=True)
                record = json.loads(line)
                require((record['n'], Q(record['h']), Q(record['kappa'])) == param,
                        'parameter mismatch at '+str(i))
                update(verify(record), record)
    report = dict(rows=len(rows), distinct=len(set(rows)), branches=dict(tally),
                  ranks=dict(sorted(ranks.items())), weights=edges,
                  maximum_pivot_bits=maxbits, rounding_bits=dict(sorted(priorities.items())))
    if generate:
        dest.with_suffix('').with_suffix('.json').write_text(
            json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print('Exact checks passed', json.dumps(report, sort_keys=True), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true')
    parser.add_argument('--file', type=Path, default=DEST)
    args = parser.parse_args()
    run(args.generate, args.file)
