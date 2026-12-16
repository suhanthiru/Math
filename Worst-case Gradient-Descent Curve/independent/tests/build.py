"""Compile a second proof of THG Conjecture 3.

No submitted Lean package, submitted source, project-generated .olean
or compiled reviewer module may be present on the initial import path.
Use a new folder and the pinned compiled mathlib installation.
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

MODULES="""AuditTarget AuditDomain AuditEquiv AuditRate AuditSource
JetAlgebra ScalarFlow Eliminate Flow CompactChoice Ledger FiniteEstimate DirectedTests
Dyadic Sample DirectUpper AuditRadial AuditRays Independent""".split()

TARGETS=["Referee.Conjecture3","Referee.Sharp","Referee.AllCases",
         "Referee.Source.Claim","Referee.Source.Tight"]

CORE="""join sector raise lower decrease cost terminal
S_link S_geom S_poly E_nonneg Balanced.order Balanced.add_mass Balanced.save_mass
eliminate translate consume_up consume_down advance_budget begin_flow advance
balanced_history diagonal choose_side accumulate move first last spent close_bound
endpoint progress_inverted finite_bound cycle
Direction.contacts Direction.follows Direction.positive Direction.excess Direction.deletion
dyadic models square nonnegative scaling
scaling_exact at_zero origin_eq generates physical all_runs prescribed attained""".split()
RADIAL="""inside projection nonexpansive support model lip tangent minimum strong
actual admissible clip_ray telescope weights linear quadratic progress exhibits
attains from_upper""".split()
ROOTS=["CheckGD."+s for s in CORE]+["Referee.Radial."+s for s in RADIAL]
PIN="1f8f1d5342075b07c2454b392c44cc2294b56fcf8179671617accb025ec688ba"


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("work",type=Path,help="new directory for the independent build")
    p.add_argument("--mathlib",required=True,type=Path)
    p.add_argument("--packages",type=Path)
    p.add_argument("--exporter")
    p.add_argument("--checker")
    p.add_argument("--exports-only",action="store_true",help="use the previously built modules in work")
    a=p.parse_args()
    if bool(a.checker)!=bool(a.exporter):
        p.error("Supply both optional binaries or neither")
    work=a.work.resolve()
    lib=a.mathlib.resolve()
    packages=(a.packages or lib/".lake"/"packages").resolve()
    assert set(MODULES)==set(p.stem for p in (HERE/"lean").glob("*.lean"))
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
            assert not any((path/(stem+".olean")).exists() for stem in MODULES)
            roots.append(path)
    if not a.exports_only:
        work.mkdir(parents=True,exist_ok=False)
    else:
        assert a.exporter and a.checker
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
        assert "import THG" not in txt and not re.search(r"\bTHG\.[A-Za-z]",txt)
        print(n,sha256(data).hexdigest(),flush=True)
        assert not re.search(r"\b(elab|run_tac|run_cmd|implemented_by|extern|trustCompiler)\b",txt)
        dest=work/src.name
        if a.exports_only:
            assert dest.read_bytes()==data and (work/(n+".olean")).is_file()
            continue
        dest.write_bytes(data)
        r=subprocess.run(["lean","-o",n+".olean",src.name],cwd=work,env=env,
                         capture_output=True,encoding="utf-8")
        if r.returncode or r.stderr:
            raise RuntimeError(r.stdout+"\n"+r.stderr)
        for row in r.stdout.splitlines():
            assert row.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]"),row
            print(row)
        assert r.stdout.count("depends on axioms:")==txt.count("#print axioms")
    print("Validated inputs for",len(MODULES),"modules in isolation.",flush=True)
    if a.exporter:
        def exe(s):
            return str(Path(s).resolve()) if ("/" in s or "\\" in s) else s
        env["LEAN_SYSROOT"]=subprocess.check_output(["lean","--print-prefix"],env=env,cwd=work,
                           encoding="utf-8").strip()
        for mod,claims,file in [("AuditSource",TARGETS,"target"),
                                ("Independent",TARGETS+ROOTS,"independent")]:
            src=work/(file+".ndjson")
            with src.open("wb") as f:
                subprocess.run([exe(a.exporter),mod,"--",*claims],env=env,cwd=work,stdout=f,check=True)
            h=sha256(src.read_bytes()).hexdigest()
            print(file,src.stat().st_size,h,flush=True)
            if file=="target":
                assert h==PIN, "The independent target differs from the first audit"
                target=src
        with target.open("rb") as f,src.open("rb") as g:
            while buf:=f.read(1<<20):
                assert g.read(len(buf))==buf
        print("The archived target is the exact prefix of the combined stream.",flush=True)
        subprocess.run([sys.executable,"-I","-S","-u",str(HERE/"tests"/"verify.py"),
                        str(src),str(work/"verification"),"--checker",exe(a.checker)],
                       env=env,cwd=work,check=True)
    print("Build check complete.",flush=True)


if __name__=="__main__":
    main()
