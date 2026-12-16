"""Check source hashes, archived results and the optional fresh replay."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
RESULT=ROOT/"results"
sys.path.insert(0,str(HERE))
from build import MODULES,ROOTS,PIN
from verify import GOALS,PRINT,PREFIX,AXIOMS


def read(name):
    return json.loads((RESULT/name).read_bytes())


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--replay",type=Path,help="folder produced by verify.py")
    p.add_argument("--referee",type=Path,help="optional first review directory")
    p.add_argument("--quick",action="store_true",help="skip the rational stress grid")
    args=p.parse_args()
    v=read("inventory.json")
    assert len(v)==9 and all(k["actual"]==k["required"] and not k["tracked_changes"] for k in v.values())
    out=read("summary.json")
    log=(RESULT/"build.txt").read_text(encoding="utf-8-sig")
    assert set(MODULES)==set(f.stem for f in (ROOT/"lean").glob("*.lean"))
    for mod in MODULES:
        src=(ROOT/"lean"/(mod+".lean")).read_bytes()
        assert mod+" "+sha256(src).hexdigest()+"\n" in log
        if mod in MODULES[:5] and args.referee:
            assert (args.referee/"lean"/(mod+".lean")).read_bytes()==src
    if args.referee:
        assert PIN in (args.referee/"results"/"offline.txt").read_text(encoding="utf-8-sig")
    assert "target "+str(PREFIX)+" "+PIN in log
    assert "independent "+str(out["bytes"])+" "+out["sha256"] in log
    assert "Checked "+str(out["total_declarations"])+" declarations with no errors" in log
    assert "External verification complete for "+str(len(ROOTS))+" named roots." in log
    assert log.strip().endswith("Build check complete.")
    assert out["theorem_types"]==GOALS
    assert out["named_roots"]==sorted(ROOTS) and out["axioms"]==sorted(AXIOMS)
    assert out["rejected"]==["proposition_as_proof.ndjson","incorrect_theorem.ndjson"]
    for name in out["rejected"]:
        assert "Rejected "+name+" at the proof-type equality check." in log
    digest=read("digest.json")
    assert digest["stream"]=={a:out[a] for a in ("bytes","sha256")}
    assert out["CheckGD.all_runs"]["radial"]==out["Referee.Radial.attains"]["upper"]==[]
    assert "CheckGD.cycle" in out["CheckGD.all_runs"]["upper"]
    assert "CheckGD.Direction.deletion" in ROOTS
    assert "CheckGD.Direction.deletion" not in out["CheckGD.all_runs"]["upper"]
    for root in GOALS:
        assert out[root]["axioms"]==sorted(AXIOMS)
    pretty=(RESULT/"types.txt").read_text(encoding="utf-8")
    for name in PRINT:
        assert re.search(r"(theorem|def) "+re.escape(name)+r"\b",pretty)
    for n,t in GOALS.items():
        assert "theorem "+n+" : "+t in pretty
    if args.replay:
        assert out==json.loads((args.replay/"summary.json").read_bytes())
        assert pretty==(args.replay/"independent.types.txt").read_text(encoding="utf-8")
        print("The new replay agrees on all references, declarations, hashes and printed types.")
    note=(ROOT/"note"/"verification.tex").read_text(encoding="utf-8-sig")
    for x in (f"{len(ROOTS)} named theorems",f"{out['total_declarations']:,} declarations",f"{PREFIX:,} bytes"):
        assert x in note,x
    doc=(ROOT/"README.md").read_text(encoding="utf-8-sig")
    for k in re.findall(r"\]\(([^)\s]+)\)",doc):
        target=k.split("#",1)[0]
        if target and "://" not in target:
            assert (ROOT/target).is_file(),target
    print("Source hashes, dependency inventory, results, exact types and note counts agree.")
    command=[sys.executable,"-B","-I","-S"]
    subprocess.run([*command,str(HERE/"algebra.py")],check=True)
    subprocess.run([*command,str(HERE/"weights.py"),"--check",str(RESULT/"weights.json")],check=True)
    if not args.quick:
        subprocess.run([*command,str(HERE/"reconstruct.py"),str(RESULT/"weights.json")],check=True)
        job=subprocess.check_output([*command,str(HERE/"deletion.py")])
        assert json.loads(job)==read("deletion.json")
        print("Deletion identity checks and planar examples reproduced.")
        job=subprocess.check_output([*command,str(HERE/"stress.py")])
        assert json.loads(job)==read("stress.json")
        print("Exact rational stress grid reproduced.")


if __name__=="__main__":
    main()
