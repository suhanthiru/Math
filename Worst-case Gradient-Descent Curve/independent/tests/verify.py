"""External validation of the independent proof.

The original goal file and the combined proof have a byte-identical
prefix. Check the exact two closed types, the reference graph, the axiom
list, the complete kernel stream, and two distinct negative controls.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import gzip
import json
import re
import shutil
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
sys.path.insert(0,str(Path(__file__).resolve().parent))
from build import ROOTS,TARGETS,PIN
from dependencies import inspect

AXIOMS=["propext","Classical.choice","Quot.sound"]
GOALS={"CheckGD.all_runs":"Referee.Source.Claim","CheckGD.attained":"Referee.Source.Tight"}
PRINT="""Referee.Space Referee.Source.epi Referee.Source.subgradient Referee.Source.Smooth
Referee.Source.rhs Referee.Source.Claim Referee.Source.Outcomes Referee.Source.Tight
CheckGD.all_runs CheckGD.attained Referee.Radial.objective Referee.Radial.field
Referee.Radial.Run Referee.Radial.AtPair Referee.Radial.exhibits Referee.Radial.attains
CheckGD.prescribed CheckGD.physical CheckGD.U CheckGD.V CheckGD.slack CheckGD.origin
CheckGD.Walk CheckGD.Feasible CheckGD.factor CheckGD.cycle CheckGD.finite_bound
CheckGD.balanced_history CheckGD.Direction.outer CheckGD.Direction.path CheckGD.Direction.deletion""".split()
PREFIX=91896972


def check(exe,src,folder,wrong=False):
    pretty=folder/(src.stem+".types.txt")
    config=folder/(src.stem+".json")
    pretty.write_bytes(b"")
    cfg=dict(export_file_path=src.resolve().as_posix(),use_stdin=False,num_threads=2,
             stack_size_bytes=134217728,permitted_axioms=AXIOMS,unpermitted_axiom_hard_error=True,
             nat_extension=True,string_extension=True,print_success_message=True,
             pp_declars=PRINT if not wrong else [],pp_to_stdout=False,pp_output_path=pretty.as_posix(),
             pp_options=dict(proofs=False,universes=False,explicit=False,width=108,indent=2))
    config.write_text(json.dumps(cfg,indent=2),encoding="utf-8")
    r=subprocess.run([exe,str(config)],capture_output=True,encoding="utf-8",errors="replace")
    if wrong:
        assert r.returncode and "with no errors" not in r.stdout
        assert "self.def_eq" in r.stderr,r.stderr[:650]
        print("Rejected",src.name,"at the proof-type equality check.",flush=True)
        return None
    m=re.fullmatch(r"Checked (\d+) declarations with no errors",r.stdout.strip())
    if r.returncode or not m:
        raise RuntimeError((r.stderr+r.stdout)[:1100])
    print(m.group(0),flush=True)
    txt=pretty.read_text(encoding="utf-8")
    for name in PRINT:
        assert ("theorem "+name in txt or "def "+name in txt),name
    for name,t in GOALS.items():
        assert "theorem "+name+" : "+t in txt
    return int(m.group(1))


def mutation(src,dest,at,fn):
    with src.open("rb") as a,dest.open("wb") as b:
        left=at
        while left:
            block=a.read(min(left,1<<20))
            assert block
            b.write(block)
            left-=len(block)
        z=json.loads(a.readline())
        fn(z["thm"])
        b.write(json.dumps(z,separators=(",",":")).encode()+b"\n")
        shutil.copyfileobj(a,b,1<<20)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("stream",type=Path,help="independent.ndjson or the compressed snapshot")
    p.add_argument("output",type=Path,help="new output folder")
    p.add_argument("--checker",required=True)
    a=p.parse_args()
    dest=a.output.resolve()
    dest.mkdir(parents=True,exist_ok=False)
    src=a.stream.resolve()
    if src.suffix==".gz":
        with gzip.open(src,"rb") as f,(dest/"independent.ndjson").open("xb") as g:
            shutil.copyfileobj(f,g,1<<20)
        src=dest/"independent.ndjson"
    with src.open("rb") as f:
        assert sha256(f.read(PREFIX)).hexdigest()==PIN
    print("Matched",PREFIX,"bytes of the frozen statement.",flush=True)
    data,off,typ=inspect(src,TARGETS,GOALS,set(ROOTS))
    assert data["axioms"]==sorted(AXIOMS)
    print("Expected closed types",GOALS,flush=True)
    print("Stream",data["bytes"],data["sha256"],flush=True)
    print("No declaration in the submission namespace. Axioms",data["axioms"],flush=True)
    assert check(a.checker,src,dest)==data["total_declarations"]
    first=dest/"proposition_as_proof.ndjson"
    second=dest/"incorrect_theorem.ndjson"
    def bad_proof(v):
        assert v["value"]!=v["type"]
        v["value"]=v["type"]
    def bad_type(v):
        assert v["type"]==typ["CheckGD.attained"]!=typ["CheckGD.all_runs"]
        v["type"]=typ["CheckGD.all_runs"]
    mutation(src,first,off["CheckGD.all_runs"],bad_proof)
    check(a.checker,first,dest,True)
    mutation(src,second,off["CheckGD.attained"],bad_type)
    check(a.checker,second,dest,True)
    data["rejected"]=[first.name,second.name]
    (dest/"summary.json").write_text(json.dumps(data,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print("External verification complete for",len(ROOTS),"named roots.",flush=True)


if __name__=="__main__":
    main()
