"""Recreate the independent exact arithmetic suite from the original ZIP."""
import argparse
from pathlib import Path
import os
import sys
import json
import subprocess

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def compare(src,dst):
    # Compare as JSON to ignore platform line ending differences.
    assert json.loads(src.read_bytes())==json.loads(dst.read_bytes()),src


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("archive",type=Path)
    ap.add_argument("work",type=Path,help="new, empty audit workspace")
    a=ap.parse_args()
    work=a.work.resolve()
    work.mkdir(parents=True,exist_ok=False)
    here=Path(__file__).resolve().parent
    saved=here.parent/"results"
    env=os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"]="1"
    env["PYTHONUTF8"]="1"
    def run(name,*args):
        print("Checking",name,flush=True)
        cmd=[sys.executable,"-u",str(here/(name+".py")),*map(str,args)]
        with (work/(name+".txt")).open("wb") as out:
            q=subprocess.run(cmd,env=env,stdout=out)
        if q.returncode:
            print((work/(name+".txt")).read_text("utf-8")[-1400:])
            raise RuntimeError(name)
    run("integrity",a.archive,"--extract",work,"--out",work/"integrity.json")
    compare(saved/"integrity.json",work/"integrity.json")
    base=work/"THG-Conjecture-3"
    for script,key,read in [("local_identities","identities",False),
                            ("geometry","geometry",False),
                            ("figures","figures",True),
                            ("midpoint","midpoint",False),
                            ("locality","locality",False),
                            ("gap","gap",False),
                            ("smoothing","smoothing",False),
                            ("polytope_stress","polytope",False),
                            ("independent_records","records",True),
                            ("independent_algebraic","algebraic",True),
                            ("dual_rows","dual_rows",True),
                            ("single_edge","single_edge",False),
                            ("generate_sparse","sparse_weights",False),
                            ("sparse","sparse",False),
                            ("sparse_grid","sparse_grid",False),
                            ("sparse_controls","sparse_controls",False),
                            ("negative_controls","controls",True),
                            ("independent_grid","grid",True)]:
        dst=work/(key+".json")
        opts=["--weights",work/"sparse_weights.json"] if script in (
            "sparse","sparse_grid","sparse_controls") else []
        run(script,*([base] if read else []),*opts,"--out",dst)
        compare(saved/dst.name,dst)
    run("weak_data",saved/"weak_data.json")
    print("Every saved exact check passed and all regenerated JSON reports agree.",flush=True)


if __name__=="__main__":
    main()
