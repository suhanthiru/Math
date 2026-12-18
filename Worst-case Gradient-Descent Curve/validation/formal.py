"""Build all formal sources from scratch with cached external libraries.

The optional pair --exporter and --checker also runs the external kernel,
negative controls, and comparisons against the reference exports.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
STAGES = ("main", "isolated", "second", "supplement")
SHARED = ("AuditTarget", "AuditDomain", "AuditEquiv", "AuditRate", "AuditSource")
STREAMS = {
    "statement": (91896972, "1f8f1d5342075b07c2454b392c44cc2294b56fcf8179671617accb025ec688ba"),
    "isolated": (149737170, "857ce9fdd32a6e917a435c0991a558399073774909aa640b0cff5e0687e99b1e"),
    "joint": (175017836, "e963172859e28bbcf92fadc2be3af84bb50f75cb3b8e17b5bd3d0907a39922c6"),
    "second": (153334001, "a93b3b44954d833eab270025bc78fa997064f034791e733ae2430813fba9fa56"),
}


def digest(path):
    with path.open("rb") as stream:
        h = sha256()
        while block := stream.read(1024**2):
            h.update(block)
    return h.hexdigest()


def stream_matches(path, which):
    result = (path.stat().st_size, digest(path))
    print(which, *result, flush=True)
    if result != STREAMS[which]:
        raise ValueError(f"{which} export differs from the reference. Check versions and architecture.")


def compare(source, saved):
    ref = ROOT / saved
    if ref.suffix == ".json":
        eq = json.loads(source.read_bytes()) == json.loads(ref.read_bytes())
    else:
        eq = source.read_text("utf-8-sig").strip() == ref.read_text("utf-8-sig").strip()
    if not eq:
        raise ValueError("Different from " + saved)
    print("Matched", saved, flush=True)


def stage_main(work):
    base = work / "THG-Conjecture-3"
    base.mkdir(parents=True, exist_ok=False)
    hashes = {}
    for pattern in ("lean/*.lean", "lean/THG/*.lean", "lean/lakefile.toml", "lean/lean-toolchain",
                    "lean/lake-manifest.json", "results/kernel-replay.txt"):
        matches = sorted(ROOT.glob(pattern))
        if not matches:
            raise FileNotFoundError(pattern)
        for source in matches:
            rel = source.relative_to(ROOT)
            dest = base / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, dest)
            hashes[rel.as_posix()] = digest(source)
    (base / "SHA256SUMS").write_bytes("".join(
        f"{hashes[key]}  {key}\n" for key in sorted(hashes)).encode("utf-8"))


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("work", type=Path, help="dedicated scratch area")
    ap.add_argument("--mathlib", type=Path, help="compiled mathlib checkout (default: lean/.lake/packages/mathlib)")
    ap.add_argument("--packages", type=Path, help="compiled sibling packages (default: beside the default mathlib, otherwise nested in it)")
    ap.add_argument("--exporter", type=Path)
    ap.add_argument("--checker", type=Path)
    ap.add_argument("--only", nargs="+", choices=STAGES, help="run only these stages, each in a fresh subdirectory")
    ap.add_argument("--compare", action="store_true", help="only inspect existing exports, without building new Lean modules")
    a = ap.parse_args()
    if (a.exporter is None) != (a.checker is None) or (a.compare and not a.checker):
        ap.error("Use the checker and exporter together. Both are required for --compare.")
    for mod in SHARED:
        name = mod + ".lean"
        if digest(ROOT / "referee/lean" / name) != digest(ROOT / "independent/lean" / name):
            raise ValueError("Independent goal sources differ in " + name)
    work = a.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    lib = (a.mathlib or ROOT / "lean/.lake/packages/mathlib").resolve(strict=True)
    pkgs = (a.packages or (lib / ".lake/packages" if a.mathlib else lib.parent)).resolve(strict=True)
    libraries = ["--mathlib", lib, "--packages", pkgs]
    extra = []
    if a.checker:
        checker = a.checker.resolve(strict=True)
        extra = ["--exporter", a.exporter.resolve(strict=True), "--checker", checker]
    env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="2")
    env.pop("PYTHONOPTIMIZE", None)

    def run(name, *options):
        print("Executing", name, flush=True)
        subprocess.run([sys.executable, "-B", "-I", "-S", "-u", str(ROOT / name), *map(str, options)],
                       cwd=ROOT, env=env, check=True)

    for step in (a.only or STAGES):
        print("Stage", step, flush=True)
        if step == "main":
            core = work / "core"
            if not a.compare:
                stage_main(core)
                run("referee/tests/lean_suite.py", core, *libraries, "--stage", "all" if extra else "lean", *extra)
            if extra:
                data = core / "export-final"
                stream_matches(data / "statement.ndjson", "statement")
                stream_matches(data / "joint.ndjson", "joint")
                run("referee/tests/print_targets.py", data, "--checker", checker)
                run("referee/tests/trace.py", data / "joint.ndjson", "--out", data / "trace.json")
                compare(data / "expanded.txt", "referee/results/expanded.txt")
                compare(data / "trace.json", "referee/results/trace.json")
        elif step == "isolated":
            target = work / "isolated"
            if not a.compare:
                run("referee/tests/statement_only.py", target, *libraries, *extra)
            if extra:
                stream_matches(target / "target.ndjson", "statement")
                stream_matches(target / "independent.ndjson", "isolated")
                compare(target / "independent.types.txt", "referee/results/standalone-types.txt")
        elif step == "second":
            other = work / "second"
            if not a.compare:
                run("independent/tests/build.py", other, *libraries, *extra)
            if extra:
                stream_matches(other / "target.ndjson", "statement")
                stream_matches(other / "independent.ndjson", "second")
                compare(other / "verification/summary.json", "independent/results/summary.json")
                compare(other / "verification/independent.types.txt", "independent/results/types.txt")
        elif step == "supplement" and not a.compare:
            run("output/check_proximal.py", *libraries)
        print("Completed", step, flush=True)
    print("PASS. Requested formal comparisons completed." if a.compare else "PASS. Requested formal checks completed.")


if __name__ == "__main__":
    main()
