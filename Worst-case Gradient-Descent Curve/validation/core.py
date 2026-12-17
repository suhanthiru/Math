"""Replay the paper's checks in a fresh scratch directory. Never write in the source tree."""
import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def equivalent(a, b):
    if a.name.endswith(".jsonl.gz"):
        with gzip.open(a) as left, gzip.open(b) as right:
            if left.read() == right.read():
                return
    elif a.suffix == ".json":
        if json.loads(a.read_bytes()) == json.loads(b.read_bytes()):
            return
    elif a.read_bytes().replace(b"\r\n", b"\n") == b.read_bytes().replace(b"\r\n", b"\n"):
        return
    raise ValueError(f"Reconstruction mismatch in {a.relative_to(ROOT)}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work", type=Path, help="a new scratch directory")
    ap.add_argument("--regenerate", action="store_true", help="also reconstruct all duals (needs SymPy)")
    ap.add_argument("--models", action="store_true", help="check the two PEP encodings (requires the numerical packages)")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("Use a Python interpreter with assertions enabled")
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    for folder in ("results", "manuscript", "src"):
        shutil.copytree(ROOT / folder, work / folder, ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
    logs = work / "logs"
    logs.mkdir()
    env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE", None)
    records = []

    def run(name, *options, packages=False, isolated=False):
        command = ["-B", "-u"] + (["-I"] if isolated else []) + ([] if packages else ["-S"])
        command += [f"src/{name}.py", *options]
        print("python", *command, flush=True)
        log = logs / (f"{len(records)+1:02d}-{name}.txt")
        with log.open("wb") as out:
            ret = subprocess.run([sys.executable, *command], cwd=work, env=env,
                                 stdout=out, stderr=subprocess.STDOUT)
        if ret.returncode:
            print(log.read_text("utf-8", errors="replace")[-1800:])
            raise RuntimeError(f"{name} exited with {ret.returncode}")
        records.append({"command": ["python", *command], "exit_code": 0})
        print(log.read_text("utf-8", errors="replace").strip()[-300:], flush=True)

    def compare(pattern):
        paths = sorted(ROOT.glob(pattern))
        copies = sorted(work.glob(pattern))
        if not paths or [x.relative_to(ROOT) for x in paths] != [x.relative_to(work) for x in copies]:
            raise ValueError(f"Unexpected file list {pattern}")
        for a, b in zip(paths, copies):
            equivalent(a, b)
        print(f"Matched {len(paths)} file(s) in {pattern}", flush=True)

    print(sys.version.split()[0], flush=True)
    run("replay")
    run("rational_check", isolated=True)
    for name in ("audit_replay", "stress", "comparison_tests", "stability_tests",
                 "primitive_check", "extension_check", "grid", "figure"):
        run(name)
    for file in ("stress", "comparison", "stability", "extensions"):
        compare(f"results/{file}.json")
    for file in ("curve", "region"):
        compare(f"manuscript/{file}.tex")
    if args.models:
        run("model_tests", packages=True)
    if args.regenerate:
        for pattern in ("results/certificates/*.json", "results/rational/*.json",
                        "results/rational_summary.json", "results/grid.jsonl.gz", "results/grid.json"):
            for item in work.glob(pattern):
                item.unlink()
        run("exact", "--extended", packages=True)
        compare("results/certificates/*.json")
        run("rationalize")
        compare("results/rational/*.json")
        compare("results/rational_summary.json")
        run("grid", "--generate")
        compare("results/grid.jsonl.gz")
        compare("results/grid.json")
        run("replay")
        run("rational_check", isolated=True)
        run("grid")
    (work / "checks.json").write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
    print(f"PASS. {len(records)} processes completed. All requested reconstructions matched.")


if __name__ == "__main__":
    main()
