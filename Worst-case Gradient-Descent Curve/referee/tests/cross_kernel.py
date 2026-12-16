"""Run *after* building the audited Lean files. External kernel reproduction.

Needs lean4export (tag v4.24.0) and Nanoda (see README). LEAN_PATH must
resolve the reviewer's files, the checked library and all of its dependencies.
The mathlib-only target is exported first. Its declaration stream must be
identical at the front of a joint export that includes the proposed proofs.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
sys.stdout.reconfigure(encoding='utf-8')

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

TARGETS = ["Referee.Conjecture3","Referee.Sharp","Referee.AllCases"]
REVIEW = ["Referee.original_checked","Referee.sharp_checked","Referee.all_checked","Referee.printed",
          "Referee.Class.covers","Referee.Class.actual","Referee.same_values",
          "Referee.denominator","Referee.answer_forms","Referee.regular_denominator",
          "Referee.polynomial_matches","Referee.zero_iterations","Referee.zero_rate"]
EXTRA_LIBS = ["AuditRetention","AuditPrimitive","AuditProx","AuditGeometry","EdgeWitness"]
EXTRAS = """Referee.exact_history Referee.weights_strict Referee.positive_floor
Referee.retain Referee.history_general Referee.history_iff Referee.primitive_difference
Referee.obstruction Referee.prox_exists Referee.prox_bound Referee.Face.decompose
Referee.Face.widths Referee.Face.diameter Referee.Edges.local_failure""".split()
GAP_LIBS=["AuditGapSharp","AuditGapSwitch"]
GAP="""Referee.Boundary.upper_large Referee.Boundary.attained_large Referee.Boundary.specific
Referee.Gap.left_cert Referee.Gap.right_cert Referee.Gap.upper Referee.Gap.sharp
Referee.Gap.coincide Referee.Gap.unique_switch Referee.Gap.after_gradient""".split()
SOURCE_TARGETS=["Referee.Source.Claim","Referee.Source.Tight"]
SOURCE=["Referee.Source.claim_checked","Referee.Source.tight_checked",
        "Referee.Source.class_iff","Referee.Source.subgradient_iff",
        "Referee.Source.finite","Referee.Source.lift_iff","Referee.Source.same_outcomes",
        "Referee.Source.rhs_eq"]
GOAL_TYPES=dict(zip(REVIEW[:3],TARGETS))
ALLOWED = ["propext","Classical.choice","Quot.sound"]
ARCHIVED = """THG.gradient_upper THG.gradient_attained THG.sharp_line THG.optimum
THG.gradient_rigidity THG.gradient_attained_space THG.orthogonal_example
THG.terminal_region THG.realize_region THG.sharp_space THG.balanced_example
THG.prox_upper THG.prox_attained THG.prox_region THG.prox_realize_region
THG.Region.gap THG.Region.gap_possible THG.prox_gap_bound THG.prox_gap_attained
THG.conjecture_three THG.sharp_all_steps THG.best_step THG.best_equal_curvature
THG.near_modes THG.textbook""".split()


def export(exe, imports, claims, path):
    cmd = [exe,*imports,"--",*claims]
    print("Exporting",imports,"to",path.name,flush=True)
    with path.open("wb") as out:
        subprocess.run(cmd,stdout=out,check=True)
    meta=json.loads(path.open("rb").readline())["meta"]
    assert meta["lean"]["version"]=="4.24.0"
    assert meta["format"]["version"]=="3.1.0"
    print(meta,path.stat().st_size,"bytes",flush=True)


def compare(small,large):
    with small.open("rb") as f,large.open("rb") as g:
        while block:=f.read(1<<20):
            assert block==g.read(len(block)), "target changed in full environment"
    print("The complete mathlib-only target stream is the prefix of the joint stream.",flush=True)


def inspect(path,expected):
    names={0:""}
    ax=[]
    bodies={}
    types={}
    hits={}
    offset=0
    checksum=sha256()
    with path.open("rb") as f:
        for raw in f:
            checksum.update(raw)
            if (b'"in":' in raw or b'"const":' in raw or b'"axiom":' in raw or
                b'"thm":' in raw or b'"def":' in raw):
                o=json.loads(raw)
                if "in" in o:
                    d=o["str"] if "str" in o else o["num"]
                    n=names[d["pre"]]
                    names[o["in"]]=(n+"." if n else "")+str(d.get("str",d.get("i")))
                elif "const" in o:
                    n=names[o["const"]["name"]]
                    if n in TARGETS:
                        assert not o["const"]["us"]
                        types[o["ie"]]=n
                elif "axiom" in o:
                    ax.append(names[o["axiom"]["name"]])
                elif "thm" in o or "def" in o:
                    key="thm" if "thm" in o else "def"
                    d=o[key]
                    n=names[d["name"]]
                    if n in expected:
                        assert key=="thm" and "value" in d and n not in hits
                        hits[n]=offset
                        if n in GOAL_TYPES:
                            assert d["levelParams"]==[]
                            assert types[d["type"]]==GOAL_TYPES[n]
                    if n in TARGETS:
                        assert key=="def" and "value" in d and d["safety"]=="safe"
                        bodies[n]=d["value"]
            offset+=len(raw)
    assert set(hits)==set(expected) and set(bodies)==set(TARGETS)
    assert set(ax)==set(ALLOWED), ax
    print("Exact closed goal types and proof bodies found. Axioms",ax,flush=True)
    print("SHA256",checksum.hexdigest(),flush=True)
    return hits[REVIEW[0]]


def run_checker(exe,src,negative=False):
    cfg=dict(export_file_path=src.resolve().as_posix(), use_stdin=False, num_threads=2,
             stack_size_bytes=134217728,permitted_axioms=ALLOWED,
             unpermitted_axiom_hard_error=True,nat_extension=True,
             string_extension=True, print_success_message=True,
             pp_declars=[*GOAL_TYPES,REVIEW[3]],pp_to_stdout=False,
             pp_output_path=src.with_suffix(".types.txt").resolve().as_posix(),
             pp_options=dict(proofs=False,universes=False,explicit=False,width=100,indent=2))
    # Nanoda opens an existing destination in write mode.
    src.with_suffix(".types.txt").write_bytes(b"")
    config=src.with_suffix(".json")
    config.write_text(json.dumps(cfg,indent=2),encoding="utf-8")
    print("Running independent type checker on",src.name,flush=True)
    p=subprocess.run([exe,str(config)],capture_output=True,encoding="utf-8",errors="replace")
    if negative:
        assert p.returncode!=0 and "with no errors" not in p.stdout, "bad proof accepted"
        print("Rejected altered proof term, exit",p.returncode,flush=True)
        assert "self.def_eq" in p.stderr, p.stderr[:680]
        print("Expected failure of definitional equality of the purported proof type.",flush=True)
    else:
        if p.returncode or not re.fullmatch(r"Checked \d+ declarations with no errors",p.stdout.strip()):
            print(p.stderr[:2900],p.stdout[:900],flush=True)
            raise RuntimeError("External checker failed")
        pretty=src.with_suffix(".types.txt").read_text(encoding="utf-8")
        assert all(s in pretty for s in [*GOAL_TYPES,REVIEW[3]])
        print(p.stdout.strip(),flush=True)
        print(pretty.split("theorem Referee.printed")[0].strip(),flush=True)


def negative_control(src,offset,dest):
    """On a separate copy, give the proposition itself as its purported proof."""
    with src.open("rb") as f,dest.open("wb") as g:
        left=offset
        while left:
            x=f.read(min(1<<20,left))
            assert x
            g.write(x)
            left-=len(x)
        obj=json.loads(f.readline())
        v=obj["thm"]
        assert v["value"]!=v["type"]
        v["value"]=v["type"]
        g.write(json.dumps(obj,separators=(",",":")).encode("utf-8")+b"\n")
        while x:=f.read(1<<20):
            g.write(x)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("out",type=Path,help="temporary working directory")
    ap.add_argument("--exporter",default="lean4export")
    ap.add_argument("--checker",default="nanoda_bin")
    ap.add_argument("--focused",action="store_true",help="just the target and THG.textbook")
    ap.add_argument("--control",action="store_true")
    ap.add_argument("--reuse",action="store_true",help="debug existing NDJSON files")
    ap.add_argument("--extras",action="store_true",help="also check the supplementary proof tests")
    ap.add_argument("--gap",action="store_true",help="add the one-step proximal gap theorems")
    ap.add_argument("--source",action="store_true",help="also check the WithTop extended-valued statements")
    ap.add_argument("--kink",action="store_true",help="add strict nonattainment under extra regularity")
    a=ap.parse_args()
    a.out.mkdir(exist_ok=True,parents=True)
    small=a.out/"statement.ndjson"
    big=a.out/"joint.ndjson"
    libs=["AuditFull"]+([] if a.focused else ["THG"])
    claims=REVIEW+(["THG.textbook"] if a.focused else ARCHIVED)
    if a.extras:
        libs += EXTRA_LIBS
        claims += EXTRAS
    if a.gap:
        libs += GAP_LIBS
        claims += GAP
    statement_import = "AuditRate"
    if a.source:
        statement_import = "AuditSource"
        TARGETS.extend(SOURCE_TARGETS)
        GOAL_TYPES.update(zip(SOURCE[:2],SOURCE_TARGETS))
        libs += ["AuditSourceProof"]
        claims += SOURCE
    if a.kink:
        libs += ["AuditKink"]
        claims += ["Referee.Kink.two_contacts","Referee.Kink.strict","Referee.Kink.perturbation"]
    if not a.reuse:
        export(a.exporter,[statement_import],TARGETS,small)
        export(a.exporter,libs,TARGETS+claims,big)
    compare(small,big)
    pos=inspect(big,claims)
    run_checker(a.checker,big)
    if a.control:
        broken=a.out/"negative-control.ndjson"
        negative_control(big,pos,broken)
        run_checker(a.checker,broken,negative=True)
    print("Independent recheck passed for",len(claims),"explicit theorems.",flush=True)


if __name__=="__main__":
    main()
