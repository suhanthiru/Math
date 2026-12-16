"""Replay named theorem closures from check_kernel.py --keep DIR."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

TARGETS = {"T8": "T8.noIntegerContraction", "T8Facet": "T8.facet", "Validity": "T8.valid"}


def replay(build, binary, module):
    name = TARGETS[module]
    start = time.monotonic()
    env = dict(os.environ, LEAN_PATH=str(build.resolve()))
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        data = Path(tmp).resolve() / "export.jsonl"
        cfg = data.with_suffix(".json")
        cfg.write_text(json.dumps(dict(export_file_path=str(data),
            permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
            unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
            print_success_message=True, pp_declars=[name], pp_to_stdout=True)), encoding="utf8")
        print("Exporting", name, flush=True)
        with data.open("wb") as out:
            subprocess.run([binary / "leanexport", module, "--", name],
                           stdout=out, env=env, check=True)
        print(data.stat().st_size, "bytes", flush=True)
        report = subprocess.run([binary / "nanoda_bin", cfg], check=True,
                                stdout=subprocess.PIPE, encoding="utf8").stdout
        print(report.encode("ascii", "backslashreplace").decode(), flush=True)
        if "theorem " + name + " " not in report or "with no errors" not in report:
            raise RuntimeError("Missing theorem or success report for " + name)
        print(name, "passed in", round(time.monotonic()-start), "seconds", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--module", choices=TARGETS)
    args = parser.parse_args()
    for module in ([args.module] if args.module else TARGETS):
        replay(args.build, args.bin.resolve(), module)


