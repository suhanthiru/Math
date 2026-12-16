"""Exercise the conversion throughout the minimum-degree-two rank census.

First run rank.rs and verify_rank.py, or use reproduce.py --stress.  For
each graph start blank, then start from a minimum partial coloring. When
the resistance is positive, find the latter independently, without any
separation or degree restriction. Also preserve one feasible pattern of
missing colors while protecting each admissible root in turn.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import islice
from pathlib import Path

from check_unsat import read_graph
from construct import construct
from test_boundary import witnesses
from test_joint import inspect
from verify_construct import identify, validate


def check_chunk(lines):
    counts, stats = Counter(), Counter()
    for row in lines:
        raw, _, word = row.rstrip().split(b'\t')
        n, es = read_graph(raw)
        try:
            from_blank = construct(n, es, stats=stats)
            if word == b'UNSAT':
                assert from_blank is None
                counts[n,identify(n, es)] += 1
                continue
            r = validate(n, es, word.decode('ascii'))
            k = validate(n, es, from_blank)
            assert k >= r
            counts[n,'blank'] += 1
            counts[n,'optimal blank'] += int(r == k)
            if r == 0:
                start = word.decode('ascii')
            else:
                counts[n,'positive'] += 1
                m, possible = witnesses(n, es, first=True)
                assert r == m
                sig, start = next(iter(possible.items()))
                for root, missing in enumerate(sig):
                    if missing:
                        inspect(n, es, start, root, sig, r, stats)
                        counts[n,'root'] += 1
            from_min = construct(n, es, start, stats=stats)
            assert validate(n, es, from_min) == r
            counts[n,'optimal input'] += 1
        except Exception as exc:
            raise AssertionError(raw) from exc
    return counts, stats


def chunks(f):
    while batch := list(islice(f, 1024)):
        yield batch


def main(limit, jobs):
    totals, stats = Counter(), Counter()
    with Path(f'.cache/rank{limit}.tsv').open('rb') as f, ProcessPoolExecutor(jobs) as pool:
        for i,(counts, moves) in enumerate(pool.map(check_chunk,chunks(f)),1):
            totals.update(counts)
            stats.update(moves)
            if i % 100 == 0:
                print('Checked',i * 1024,'rows',flush=True)
    print('n, valid blank, optimal blank, optimal input, positive, joint root runs')
    fields = ['blank','optimal blank','optimal input','positive','root']
    for n in range(3,limit+1):
        assert totals[n,'blank'] == totals[n,'optimal input']
        print(n,*(totals[n,k] for k in fields))
    print('Total', *(sum(totals[n,k] for n in range(3,limit+1)) for k in fields))
    assert totals[10,'petersen'] == int(limit >= 10)
    assert totals[12,'tietze'] == int(limit >= 12)
    print('Exceptions',totals[10,'petersen'],'Petersen,',totals[12,'tietze'],'Tietze')
    print('All conversions valid. Moves',sorted(stats.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--limit',type=int,default=16)
    parser.add_argument('--jobs',type=int,default=2)
    args = parser.parse_args()
    main(args.limit, args.jobs)
