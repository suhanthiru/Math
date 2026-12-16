"""Inventory the pinned external libraries used for Lean replays, if Git checkouts."""
from pathlib import Path
import argparse,subprocess,json
if not __debug__:
    raise RuntimeError("Run without -O")

def git(root,*args):
    return subprocess.check_output(["git","-C",str(root),*args],encoding="utf-8").strip()

def main():
    p=argparse.ArgumentParser()
    p.add_argument("base",type=Path)
    p.add_argument("mathlib",type=Path,help="root of mathlib checkout")
    p.add_argument("--packages",type=Path,help="location of its sibling or nested packages")
    p.add_argument("--out",type=Path)
    args=p.parse_args()
    root=args.mathlib
    packages=args.packages or root/".lake"/"packages"
    m=json.loads((args.base/"lean"/"lake-manifest.json").read_bytes())
    data={}
    for entry in m["packages"]:
        k=entry["name"]
        dep=root if k=="mathlib" else packages/k
        d=dict(required=entry["rev"])
        if (dep/".git").exists():
            d["actual"]=git(dep,"rev-parse","HEAD")
            d["tracked_changes"]=len(git(dep,"status","--untracked-files=no","--porcelain").splitlines())
        d["library_dir"]=(dep/".lake"/"build"/"lib"/"lean").is_dir()
        data[k]=d
    print(json.dumps(data,indent=2))
    if args.out:
        args.out.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    for k,d in data.items():
        if "actual" in d:
            assert d["actual"]==d["required"] and d["tracked_changes"]==0,k

if __name__=="__main__":
    main()
