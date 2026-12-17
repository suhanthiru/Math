"""Disjoint driver for one necessary case of Erdos 617. Python 3.10+."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from time import monotonic

TOTAL = 128
CONTROL = (5, 1, 0, 0, 0, 0, 1, 1, 2)
SIX = (12, 2, 0, 0, 0, 1, 7, 8)


def tails(n, count, start=0):
    if count == 0:
        if n == 0:
            yield ()
        return
    for x in range(start, n//count+1):
        for rest in tails(n-x, count-1, x):
            yield (x,) + rest


def manifest():
    for lam in range(20):
        for h in range(lam+1):
            for d in tails(lam-h, 7):
                yield (lam, h, *d)


def run_one(exe, key, out, six=False):
    opts = [str(Path(exe).resolve())]
    if six:
        opts.append("--six")
    subprocess.run(opts, input=" ".join(map(str, key))+"\n",
                   text=True, stdout=out, check=True)


def fingerprint(exe):
    here = Path(__file__).resolve().parent
    files = [here/name for name in ("seven.rs", "shards.py", "check.py")]
    # Normalize text so transfers with CRLF conversion are harmless.
    source = hashlib.sha256(b"\0".join(p.read_text(encoding="utf-8").encode()
                                       for p in files)).hexdigest()
    binary = hashlib.sha256(Path(exe).read_bytes()).hexdigest()
    return {"source": source, "binary": binary}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["list", "control", "run"])
    parser.add_argument("--exe", default="./seven")
    parser.add_argument("--part", type=int)
    parser.add_argument("--min-lam", type=int, default=0)
    parser.add_argument("--max-lam", type=int, default=19)
    parser.add_argument("--out", type=Path, default=Path("out"))
    args = parser.parse_args()
    if not __debug__:
        parser.error("Do not disable Python assertions")
    if not 0 <= args.min_lam <= args.max_lam <= 19:
        parser.error("Expected an inclusive lambda range within 0..19")
    all_keys = list(manifest())
    assert len(set(all_keys)) == len(all_keys) == 6475
    if args.command == "list":
        for i, row in enumerate(all_keys):
            if args.min_lam <= row[0] <= args.max_lam:
                print(i, i % TOTAL, *row)
        return
    from check import validate, sha256_file
    if args.command == "control":
        for key, six in ((CONTROL, False), (SIX, True)):
            with tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp)/"check.jsonl"
                with path.open("wb") as out:
                    run_one(args.exe, key, out, six)
                cnt, stats = validate(path, key, six)
                print("control", key, "pivots", cnt, "traces", stats)
                assert (cnt[6] > 0) == six
        return
    if args.part is None or not 0 <= args.part < TOTAL:
        parser.error("run needs --part 0..127")
    prefix = args.out / f"{args.part:03d}"
    prefix.mkdir(exist_ok=True, parents=True)
    digests = fingerprint(args.exe)
    print("build", json.dumps(digests, sort_keys=True), flush=True)
    for i, key in enumerate(all_keys):
        if i % TOTAL != args.part or not args.min_lam <= key[0] <= args.max_lam:
            continue
        path = prefix / f"{i:04d}.jsonl"
        receipt = path.with_suffix(".ok")
        if receipt.exists():
            saved = json.loads(receipt.read_text())
            assert all(saved.get(k) == v for k, v in digests.items()), "build mismatch"
            assert saved["sha256"] == sha256_file(path)
            validate(path, key)
            print("reused", i, flush=True)
            continue
        start = monotonic()
        tmp = path.with_suffix(f".{os.getpid()}.partial")
        print("start", i, key, flush=True)
        with tmp.open("wb") as out:
            run_one(args.exe, key, out)
        cnt, stats = validate(tmp, key)
        digest = sha256_file(tmp)
        tmp.replace(path)
        mark = tmp.with_suffix(".pending")
        mark.write_text(json.dumps({**digests, "sha256": digest}, sort_keys=True)+"\n")
        mark.replace(receipt)
        print("done", i, "hits", cnt[6], "traces", stats[0],
              "seconds", round(monotonic()-start, 3), digest, flush=True)


if __name__ == "__main__":
    main()
