"""Driver for the clean Lean check. Needs an installed toolchain and external libraries.

The default stages never use existing THG or audit binaries. --stage external
explicitly reuses the outputs of stages submission and review in this work area.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")

HERE=Path(__file__).resolve().parent
sys.stdout.reconfigure(encoding="utf-8")


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("work",type=Path,help="the work folder created by reproduce.py")
    ap.add_argument("--mathlib",type=Path,help="separate mathlib checkout, if available")
    ap.add_argument("--packages",type=Path,help="override the location of the other packages")
    ap.add_argument("--stage",choices=["check","submission","review","smoothness","external","lean","all"],default="lean")
    ap.add_argument("--exporter",default="lean4export")
    ap.add_argument("--checker",default="nanoda_bin")
    args=ap.parse_args()
    work=args.work.resolve()
    base=work/"THG-Conjecture-3"
    project=base/"lean"
    mathlib=(args.mathlib or project/".lake"/"packages"/"mathlib").resolve()
    packages=(args.packages or (mathlib/".lake"/"packages" if args.mathlib else mathlib.parent)).resolve()
    expected={s[66:]:s[:64] for s in (base/"SHA256SUMS").read_text(encoding="utf-8-sig").splitlines()}
    for name,h in expected.items():
        if name.startswith("lean/"):
            assert sha256((base/name).read_bytes()).hexdigest()==h,name
    manifest=json.loads((project/"lake-manifest.json").read_bytes())
    roots=[mathlib]+[packages/e["name"] for e in manifest["packages"] if e["name"]!="mathlib"]
    libs=[root/".lake"/"build"/"lib"/"lean" for root in roots]
    assert (libs[0]/"Mathlib"/"Analysis"/"Convex"/"Strong.olean").is_file(),libs[0]
    libs=[p for p in libs if p.is_dir()]
    for p in libs:
        assert not (p/"THG.olean").exists() and not (p/"THG").exists()
        assert not any(p.glob("Audit*.olean")) and not (p/"EdgeWitness.olean").exists()
    env=os.environ.copy()
    for key in ("LEAN_SYSROOT","LEAN_PATH","LEAN_SRC_PATH","LEAN_TRUST_LEVEL","LEAN_OPTS"):
        env.pop(key,None)
    env.update(ELAN_TOOLCHAIN=(project/"lean-toolchain").read_text().strip(),
               LEAN_PATH=os.pathsep.join(map(str,libs)),LEAN_NUM_THREADS="2",PYTHONUTF8="1")
    def lean(*cmd):
        return subprocess.check_output(["lean",*cmd],env=env,encoding="utf-8",cwd=project).strip()
    version=lean("--version")
    print(version,flush=True)
    assert "4.24.0" in version and "797c613eb9b6d4ec95db23e3e00af9ac6657f24b" in version
    def run(script,*extra,cwd=work):
        print("Executing",script,flush=True)
        subprocess.run([sys.executable,"-S","-u",str(HERE/(script+".py")),*map(str,extra)],
                       cwd=cwd,env=env,check=True)
    run("inventory",base,mathlib,"--packages",packages,"--out",work/"inventory.json")
    records=json.loads((work/"inventory.json").read_bytes())
    if any("actual" not in d for d in records.values()):
        print("Some dependencies have no Git metadata. The revision check is incomplete.",flush=True)
    print("External library directories:",len(libs),flush=True)
    fresh=project/"fresh"
    review=work/"review"
    gap=work/"gap"
    if args.stage in ("lean","all","submission"):
        run("clean_compile",cwd=project)
    if args.stage in ("lean","all","review"):
        run("compile_review",fresh,review,"--extras","--source")
        run("compile_review",fresh,gap,"--gap")
    smoothness=work/"smoothness"
    if args.stage in ("lean","all","review","smoothness"):
        run("compile_review",fresh,smoothness,"--kink")
    if args.stage in ("all","external"):
        for file in (fresh/"THG.olean",review/"AuditSourceProof.olean",gap/"AuditGapSharp.olean",
                     smoothness/"AuditKink.olean"):
            assert file.is_file(),file
        env["LEAN_SYSROOT"]=lean("--print-prefix")
        env["LEAN_PATH"]=os.pathsep.join(map(str,[smoothness,gap,review,fresh,*libs]))
        def exe(s):
            return str(Path(s).resolve()) if ("/" in s or "\\" in s) else s
        run("cross_kernel",work/"export-final","--extras","--gap","--source","--kink","--control",
            "--exporter",exe(args.exporter),"--checker",exe(args.checker))
    print("Stage",args.stage,"passed.",flush=True)


if __name__=="__main__":
    main()
