"""Ask the independent checker to display the final propositions and definitions.

Run after lean_suite.py --stage external or replay_export.py. The paths here
refer to elaborated proof terms. No Lean source parser, Lean binary, mathlib
installation, or tactic is used by this script.
"""
import argparse
import json
from pathlib import Path
import subprocess
import re

NAMES = """Referee.Space Referee.Source.epi Referee.Source.subgradient
Referee.Source.Smooth Referee.Source.rhs Referee.Source.Claim Referee.Source.Outcomes
Referee.Source.Tight Referee.Source.claim_checked Referee.Source.tight_checked
Referee.Source.finite Referee.Source.same_outcomes Referee.printed THG.textbook""".split()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work",type=Path,help="export directory containing joint.ndjson")
    ap.add_argument("--checker",default="nanoda_bin")
    a=ap.parse_args()
    src=(a.work/"joint.ndjson").resolve(strict=True)
    text=src.with_name("expanded.txt")
    cfg=dict(export_file_path=src.as_posix(),use_stdin=False,num_threads=2,
             stack_size_bytes=134217728,permitted_axioms=["propext","Classical.choice","Quot.sound"],
             unpermitted_axiom_hard_error=True,nat_extension=True,
             string_extension=True,print_success_message=True,
             pp_declars=NAMES,pp_to_stdout=False,pp_output_path=text.as_posix(),
             pp_options=dict(proofs=False,universes=False,explicit=False,width=108,indent=2))
    config=src.with_name("expanded.json")
    text.write_bytes(b"")
    config.write_text(json.dumps(cfg,indent=2),encoding="utf-8")
    r=subprocess.run([a.checker,str(config)],capture_output=True,encoding="utf-8",errors="replace")
    if r.returncode or not re.fullmatch(r"Checked [0-9]+ declarations with no errors",r.stdout.strip()):
        raise RuntimeError(r.stderr[:900]+r.stdout[:400])
    print(r.stdout.strip())
    body=text.read_text(encoding="utf-8")
    for n in NAMES:
        if not re.search(r"(?m)^(?:def|theorem|abbrev) "+re.escape(n)+r"\b",body):
            raise ValueError("Missing definition or theorem "+n)
    print("Displayed",len(NAMES),"declarations, including the bodies of the goal definitions.")


if __name__=="__main__":
    main()
