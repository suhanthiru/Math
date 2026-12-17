"""Independent ledger, count and witness checks for the seven-group run.

No imports from the driver. This verifies class coverage and necessary conditions
on survivors. Use --replay with the alternate build to re-evaluate the exclusions.
The replay still shares the mathematical row lemmas with the main executable.
"""
import argparse
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from math import comb
from pathlib import Path
import subprocess
import tempfile


def sha256_file(path):
    result = sha256()
    with path.open("rb") as src:
        for chunk in iter(lambda: src.read(1 << 20), b""):
            result.update(chunk)
    return result.hexdigest()


def packing(lam, six=False):
    k, a, q = (6, 2, 27) if six else (7, 1, 26)
    n = 30*k
    while True:
        b = comb(n, 2) - ((29+a)*n+q*lam+1)//2
        low = b//29
        # Test the two integer inequalities directly to avoid ceil division.
        if low < 30*comb(k, 2)+k-1:
            return 30
        if low <= 30*comb(k, 2)+k and q < 29:
            q = 29
        elif 2*low+k*q < (3*k-2)*n-60*k*(k-1):
            q += 1
        else:
            return q


def independent_manifest():
    allowed = [i for i in range(546//26+1) if i*packing(i) <= 546]
    assert allowed == list(range(20))
    result = []
    for d in combinations_with_replacement(range(20), 7):
        s = sum(d)
        if s <= 19:
            for lam in allowed[s:]:
                result.append((lam, lam-s, *d))
    assert len(result) == 6475
    return sorted(result)


def witness(key, rec, six):
    k, a, cap, floor = (6, 2, 398, 11) if six else (7, 1, 546, 9)
    lam, H, *d = key
    _, v, budget, rows = rec
    assert len(v) == len(rows) == len(d) == k and sum(v) == lam and min(v) >= 0
    assert all(type(x) is int for x in v) and type(budget) is int
    assert list(zip(d, v)) == sorted(zip(d, v))
    # Sum the private clique version of the degree restriction separately.
    n = 30*k
    bound = n*(n-1)-29*((3*k-2)*n-(2*k-1)*k*30)-n*(29+a)
    top = min([cap]+[bound-k*(29-x)*max(0, y-k+1+a) for x, y in zip(d, v)])
    assert top >= packing(lam, six)*lam
    assert budget == top-sum((29-x)*y for x, y in zip(d, v))
    incidence = [1+a+x+y for x, y in zip(d, v)]
    m = k+sum(d)
    assert sum(incidence) == 2*m+H and max(incidence) <= m
    assert all(len(row) == 7 and all(type(x) is int for x in row) for row in rows)
    assert sum(row[0] for row in rows) == m
    assert sum(row[1] for row in rows) == H
    assert sum(row[3] for row in rows) <= budget
    marks = sum(row[2] for row in rows)
    light = sum(f for x, f in zip(d, incidence) if x == 0)
    assert 0 <= light-marks <= 2*H
    for i, (c, h, z, cost, p, total, pd) in enumerate(rows):
        assert 0 <= z <= c <= incidence[i] and 0 <= h <= (k-2)*(c-z)
        assert p >= 0 and cost >= 0
        if d[i] == 0:
            assert z == 0 and h >= c
        if c > d[i]:
            need = max(floor, 29*(c-d[i]-1))
            assert total >= need and p+comb(c, 2) >= need
        for j in range(i):
            assert incidence[i]+incidence[j]-m <= 2*a+v[i]+v[j]-2
            assert incidence[i]+incidence[j]-m-H <= d[i]+d[j]
    return tuple(v)


def validate(path, key, six=False, hits=None):
    lam, h, *d = key
    assert sum(d)+h == lam+(6 if six else 0)
    assert sorted(d) == d and min(d) >= 0 and h >= 0 and lam >= 0
    assert len(d) == (6 if six else 7)
    assert lam*packing(lam, six) <= (398 if six else 546)
    with path.open(encoding="utf-8") as src:
        it = (json.loads(line) for line in src)
        assert next(it) == [0, list(key), packing(lam, six)]
        prev = None
        n = 0
        for record in it:
            if record[0] == 2:
                _, cnt, stats = record
                break
            assert record[0] == 1
            v = witness(key, record, six)
            assert prev is None or prev < v
            prev = v
            n += 1
            if hits is not None:
                hits.append(v)
        else:
            raise AssertionError("No closing row count")
        assert len(cnt) == len(stats) == 8
        assert all(type(x) is int and x >= 0 for x in cnt+stats)
        assert cnt[0] <= 1 and cnt[1] <= cnt[0]
        assert cnt[2:7] == sorted(cnt[2:7], reverse=True)
        assert stats == sorted(stats, reverse=True)
        assert cnt[6] == n == stats[-1] and cnt[7] == 0
        assert next(it) == [3, 1] and next(it, None) is None
    return cnt, stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--part", type=int)
    parser.add_argument("--min-lam", type=int, default=0)
    parser.add_argument("--max-lam", type=int, default=19)
    parser.add_argument("--replay", type=Path)
    opts = parser.parse_args()
    if not __debug__:
        parser.error("Do not disable Python assertions")
    if not 0 <= opts.min_lam <= opts.max_lam <= 19:
        parser.error("Bad lambda range")
    if opts.part is not None and not 0 <= opts.part < 128:
        parser.error("Expected --part 0..127")
    here = Path(__file__).resolve().parent
    source = sha256(b"\0".join((here/name).read_text(encoding="utf-8").encode()
                     for name in ("seven.rs", "shards.py", "check.py"))).hexdigest()
    checked = pivots = hits = trials = 0
    builds = set()
    expected = set()
    ledger = sha256()
    for i, key in enumerate(independent_manifest()):
        if opts.part is not None and i % 128 != opts.part:
            continue
        if not opts.min_lam <= key[0] <= opts.max_lam:
            continue
        path = opts.out / f"{i%128:03d}" / f"{i:04d}.jsonl"
        expected.add(path)
        receipt = json.loads(path.with_suffix(".ok").read_text())
        digest = sha256_file(path)
        assert receipt["source"] == source and receipt["sha256"] == digest, path
        builds.add(receipt["binary"])
        ledger.update(f"{i} {digest}\n".encode())
        rows = [] if opts.replay else None
        cnt, stats = validate(path, key, hits=rows)
        checked += 1
        pivots += cnt[2]
        hits += cnt[6]
        trials += stats[0]
        if cnt[6]:
            print("live", i, key, cnt[6], path, flush=True)
        if opts.replay:
            with tempfile.TemporaryDirectory() as tmp:
                repeat = Path(tmp)/"audit.jsonl"
                with repeat.open("wb") as out:
                    subprocess.run([str(opts.replay.resolve())], input=" ".join(map(str, key))+"\n",
                                   text=True, stdout=out, check=True)
                comparison = []
                validate(repeat, key, hits=comparison)
                assert rows == comparison, path
    assert checked > 0 and len(builds) == 1
    if opts.part is None and opts.min_lam == 0 and opts.max_lam == 19:
        assert checked == 6475
        assert set(opts.out.glob("*/*.jsonl")) == expected
        assert set(opts.out.glob("*/*.ok")) == {p.with_suffix(".ok") for p in expected}
    print("validated", checked, "pivots", pivots, "traces", trials, "live", hits)
    print("source", source, "binary", builds.pop(), "ledger", ledger.hexdigest())


if __name__ == "__main__":
    main()
