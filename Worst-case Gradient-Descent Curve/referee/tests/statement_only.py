"""Build eight modules against mathlib alone. No THG artifact or source required.

Optional Lean4Export + Nanoda verify a second, independent collection of
review-only terms. The claim and tightness proposition are DEFINED here.
Their proofs belong to the separate proof check in lean_suite.py.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys
import os

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

HERE=Path(__file__).resolve().parent.parent
sys.stdout.reconfigure(encoding="utf-8")
MODULES=["AuditTarget","AuditDomain","AuditEquiv","AuditRate","AuditSource","AuditScope","AuditOmission","AuditSingle"]
GOALS=["Referee.Conjecture3","Referee.Sharp","Referee.AllCases","Referee.Source.Claim","Referee.Source.Tight"]
ROOTS="""Referee.Class.covers Referee.Class.actual Referee.same_values
Referee.denominator Referee.answer_forms Referee.regular_denominator
Referee.polynomial_matches Referee.zero_iterations Referee.zero_rate
Referee.Source.class_iff Referee.Source.subgradient_iff Referee.Source.finite
Referee.Source.lift_iff Referee.Source.same_outcomes Referee.Source.rhs_eq
Referee.Scope.regular Referee.Scope.extension_limit Referee.Scope.singular_approach
Referee.Scope.segment Referee.Scope.radial Referee.Scope.mixed
Referee.Omission.margin Referee.Omission.reduced Referee.Omission.follows
Referee.Omission.missing Referee.Omission.excess Referee.Omission.strict_relaxation
Referee.Single.straddle Referee.Single.signs Referee.Single.envelope Referee.Single.violation""".split()


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path,help="new directory for the independent build")
    p.add_argument("--mathlib",required=True,type=Path)
    p.add_argument("--packages",type=Path)
    p.add_argument("--exporter")
    p.add_argument("--checker")
    a=p.parse_args()
    if bool(a.checker)!=bool(a.exporter):
        p.error("Supply both optional binaries or neither")
    work=a.work.resolve()
    lib=a.mathlib.resolve()
    packages=(a.packages or lib/".lake"/"packages").resolve()
    versions=json.loads((HERE/"results"/"inventory.json").read_bytes())
    roots=[]
    for n in sorted(versions):
        dep=lib if n=="mathlib" else packages/n
        want=versions[n]["required"]
        if (dep/".git").exists():
            head=subprocess.check_output(["git","-C",str(dep),"rev-parse","HEAD"],text=True).strip()
            assert head==want,n
        else:
            print("No Git revision data for",n,flush=True)
        path=dep/".lake"/"build"/"lib"/"lean"
        if path.is_dir():
            assert not (path/"THG.olean").exists() and not (path/"THG").exists()
            assert not any(path.glob("Audit*.olean"))
            roots.append(path)
    work.mkdir(parents=True,exist_ok=False)
    env=os.environ.copy()
    for k in ("LEAN_SYSROOT","LEAN_PATH","LEAN_SRC_PATH","LEAN_TRUST_LEVEL","LEAN_OPTS"):
        env.pop(k,None)
    env.update(ELAN_TOOLCHAIN="leanprover/lean4:v4.24.0",LEAN_NUM_THREADS="2",
               LEAN_PATH=os.pathsep.join(map(str,[work,*roots])))
    ver=subprocess.check_output(["lean","--version"],env=env,cwd=work,encoding="utf-8").strip()
    print(ver,flush=True)
    assert "4.24.0" in ver and "797c613eb9b6d4ec95db23e3e00af9ac6657f24b" in ver
    for j,n in enumerate(MODULES):
        src=HERE/"lean"/(n+".lean")
        data=src.read_bytes()
        txt=data.decode("utf-8-sig")
        for i in re.findall("^import (.*)$",txt,re.M):
            assert i.startswith("Mathlib.") or i in MODULES[:j],i
        assert not re.search(r"\b(?:admit|sorry|unsafe|axiom|native_decide)\b",txt)
        print(n,sha256(data).hexdigest(),"without THG",flush=True)
        dest=work/src.name
        dest.write_bytes(data)
        r=subprocess.run(["lean","-o",n+".olean",src.name],cwd=work,env=env,
                         capture_output=True,encoding="utf-8")
        if r.returncode or r.stderr:
            raise RuntimeError(r.stdout+"\n"+r.stderr)
        for row in r.stdout.splitlines():
            assert row.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]"),row
            print(row)
        assert r.stdout.count("depends on axioms:")==txt.count("#print axioms")
    print("Built eight review-only modules in isolation.",flush=True)
    if a.exporter:
        def exe(s):
            return str(Path(s).resolve()) if ("/" in s or "\\" in s) else s
        env["LEAN_SYSROOT"]=subprocess.check_output(["lean","--print-prefix"],env=env,cwd=work,encoding="utf-8").strip()
        pin="1f8f1d5342075b07c2454b392c44cc2294b56fcf8179671617accb025ec688ba"
        for mods,claims,file in [(["AuditSource"],GOALS,"target"),(["AuditScope","AuditOmission","AuditSingle"],GOALS+ROOTS,"independent")]:
            src=work/(file+".ndjson")
            with src.open("wb") as f:
                subprocess.run([exe(a.exporter),*mods,"--",*claims],env=env,cwd=work,stdout=f,check=True)
            size=src.stat().st_size
            h=sha256(src.read_bytes()).hexdigest()
            print(file,size,h,flush=True)
            if file=="target":
                print("Matches archived statement byte stream:",h==pin,flush=True)
                target=src
        with target.open("rb") as f,src.open("rb") as g:
            while buf:=f.read(1<<20):
                assert g.read(len(buf))==buf
        print("Same prefix for statement and independent lemmas.",flush=True)
        out=work/"independent.types.txt"
        out.write_bytes(b"")
        config=dict(export_file_path=src.as_posix(),use_stdin=False,num_threads=2,
                    stack_size_bytes=134217728,permitted_axioms=["propext","Classical.choice","Quot.sound"],
                    unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
                    print_success_message=True,pp_declars=ROOTS,pp_to_stdout=False,pp_output_path=out.as_posix(),
                    pp_options=dict(proofs=False,universes=False,explicit=False,width=108,indent=2))
        cfg=work/"independent.json"
        cfg.write_text(json.dumps(config,indent=2),encoding="utf-8")
        r=subprocess.run([exe(a.checker),str(cfg)],env=env,cwd=work,capture_output=True,encoding="utf-8")
        assert r.returncode==0 and re.fullmatch(r"Checked \d+ declarations with no errors",r.stdout.strip()),r.stderr[:700]
        print(r.stdout.strip())
        pretty=out.read_text(encoding="utf-8")
        for n in ROOTS:
            assert ("theorem "+n) in pretty,n
        print("Checked",len(ROOTS),"review theorems with no submitted proof on the search path.")


if __name__=="__main__":
    main()
