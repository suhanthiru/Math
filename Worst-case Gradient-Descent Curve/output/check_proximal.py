"""Check the two supplementary modules using precompiled Mathlib, one process at a time.

From project root: python -B -I -S output/check_proximal.py --mathlib tmp/mathlib
The dependency versions are listed in independent/results/inventory.json.
Use --lean PATH if Lean is not on PATH. No network or package changes.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
HERE = Path(__file__).resolve().parent
GOALS = {
    "ProximalStrict": ["ProximalStrict."+s for s in ("deficit","support_unique","contact","strict")],
    "SmoothPenalty": ["Penalty."+s for s in ("square","scalar_max","coordinates")]
}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib",type=Path,required=True)
    p.add_argument("--lean",default="lean")
    p.add_argument("--packages",type=Path)
    p.add_argument("--only",choices=list(GOALS))
    args=p.parse_args()
    lib=args.mathlib.resolve()
    pkgs=(args.packages or lib/".lake"/"packages").resolve()
    deps=[p/".lake"/"build"/"lib"/"lean" for p in [lib,*sorted(pkgs.iterdir())]]
    assert deps[0].is_dir()
    env=os.environ.copy()
    for key in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","LEAN_TRUST_LEVEL","LEAN_OPTS"):
        env.pop(key,None)
    env.update(LEAN_PATH=os.pathsep.join(str(p) for p in deps if p.is_dir()),
               LEAN_NUM_THREADS="1",ELAN_TOOLCHAIN="leanprover/lean4:v4.24.0")
    def capture(cmd):
        proc=subprocess.run(cmd,capture_output=True,env=env,encoding="utf-8",cwd=HERE)
        if proc.stderr or proc.returncode:
            print(proc.stderr,proc.stdout,flush=True)
            raise RuntimeError("Lean did not finish cleanly")
        return proc.stdout.strip()
    ver=capture([args.lean,"--version"])
    assert "797c613eb9b6d4ec95db23e3e00af9ac6657f24b" in ver
    ml="f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
    if (lib/".git").exists():
        assert capture(["git","-C",str(lib),"rev-parse","HEAD"])==ml
    else:
        ml+=" expected (no .git directory for comparison)"
    print(ver,"mathlib",ml,sep="\n",flush=True)
    for name,want in GOALS.items():
        if args.only and args.only!=name:
            continue
        src=HERE/(name+".lean")
        digest=sha256(src.read_bytes()).hexdigest()
        print("Checking",src.name,digest,flush=True)
        log=capture([args.lean,"-j","1",src.name])
        print(log,flush=True)
        assert not any(t in log for t in ("sorry","warning:","error:"))
        decls=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$",log,flags=re.M)
        assert sorted(k for k,v in decls)==sorted(want)
        assert all(set(v.split(", ")) <= {"propext","Classical.choice","Quot.sound"} for k,v in decls)
        assert sha256(src.read_bytes()).hexdigest()==digest
    print("Supplementary Lean checks passed.",flush=True)


if __name__=="__main__":
    if hasattr(sys.stdout,"reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
