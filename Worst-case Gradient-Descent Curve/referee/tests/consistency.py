"""Review-package consistency tests, independent of TeX and Lean installations."""
from hashlib import sha256
from fractions import Fraction as F
import json
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parent.parent
if not __debug__:
    raise RuntimeError("Assertions are required")


def txt(name):
    return (ROOT/name).read_text(encoding="utf-8-sig")


def result(name):
    return json.loads((ROOT/"results"/(name+".json")).read_bytes())


def main():
    statements={}
    for log in ["lean-final.txt","lean-smoothness.txt"]:
        data=txt("results/"+log)
        assert "warning:" not in data and "error:" not in data
        for name,h,which in re.findall(r"^([A-Z]\w*) ([0-9a-f]{64}) (with(?:out)?) THG$",data,re.M):
            assert name not in statements
            src=ROOT/"lean"/(name+".lean")
            assert h==sha256(src.read_bytes()).hexdigest(),name
            assert not re.search(r"\b(?:axiom|admit|sorry|native_decide|unsafe|trustCompiler)\b",
                                 src.read_text(encoding="utf-8-sig"))
            statements[name]=which
    assert len(statements)==19
    isolated=txt("results/standalone.txt")
    assert "Matches archived statement byte stream: True" in isolated
    assert "Same prefix for statement and independent lemmas." in isolated
    assert "Checked 31 review theorems" in isolated
    isolated_hashes=dict(re.findall(r"^([A-Z]\w*) ([0-9a-f]{64}) without THG$",isolated,re.M))
    assert len(isolated_hashes)==8 and set(isolated_hashes)-set(statements)=={"AuditScope","AuditOmission","AuditSingle"}
    for token,hsh in isolated_hashes.items():
        src=ROOT/"lean"/(token+".lean")
        assert sha256(src.read_bytes()).hexdigest()==hsh
        assert not re.search(r"\b(?:axiom|admit|sorry|native_decide|unsafe|trustCompiler)\b",src.read_text(encoding="utf-8-sig"))
    assert set(statements)|set(isolated_hashes)==set(p.stem for p in (ROOT/"lean").glob("*.lean"))
    assert len(set(statements)|set(isolated_hashes))==22
    assert "Referee.Single.violation" in txt("results/standalone-types.txt")
    assert "Referee.Single.envelope" in txt("results/standalone-types.txt")
    assert "Referee.Omission.strict_relaxation" in txt("results/standalone-types.txt")
    assert "Referee.Omission.margin" in txt("results/standalone-types.txt")
    assert "Referee.Scope.extension_limit" in txt("results/standalone-types.txt")
    assert "Referee.Scope.mixed" in txt("results/standalone-types.txt")
    for name in ("AuditTarget","AuditDomain","AuditEquiv","AuditRate","AuditSource"):
        assert statements[name]=="without"
    for n in [38,52,62,70,73]:
        text=txt("results/kernel-"+str(n)+".txt")
        assert "The complete mathlib-only target stream is the prefix" in text
        assert "Rejected altered proof term" in text
        assert "Axioms ['propext', 'Classical.choice', 'Quot.sound']" in text
        assert f"passed for {n} explicit theorems." in text
        total=int(re.search(r"Checked (\d+) declarations with no errors",text).group(1))
        print(n,"proof roots,",total,"checked declarations")
    offline=txt("results/offline.txt")
    assert "Offline replay of the checked snapshot passed." in offline
    assert "Rejected altered proof term" in offline
    assert "Checked "+str(total)+" declarations with no errors" in offline
    assert "Checked "+str(total)+" declarations with no errors" in txt("results/expanded-check.txt")
    assert "Displayed 14 declarations" in txt("results/expanded-check.txt")
    compiled=txt("results/expanded.txt")
    for term in ("Referee.Source.Claim","Referee.Source.Tight","Referee.Source.Smooth",
                 "Referee.Source.rhs","Referee.Source.Outcomes","Referee.Space"):
        assert "def "+term in compiled
    assert "theorem THG.textbook" in compiled
    assert "EuclideanSpace Real (Fin n)" in compiled
    for word in ["WithTop Real","HDiv.hDiv h L","gradient f (X N)","StrongConvexOn Set.univ",
                 "Nat.iterate","IsGreatest","Neg.neg (Nat.cast N)"]:
        assert word in compiled
    for h in re.findall(r"(?m)^\S+.* ([0-9a-f]{64})$",offline):
        assert h in txt("README.md") and h in txt("tests/replay_export.py")
    assert re.search(r"SHA256 ([0-9a-f]{64})",text).group(1) in offline
    scan=result("trace")
    assert scan["total_declarations"]==total and scan["expressions"]==3098026
    assert len(scan["unreferenced_group_names"])==980
    assert not scan["book_type"]["THG"] and not scan["book_type"]["Referee"]
    assert len(scan["book_proof"]["THG"])==216 and not scan["book_proof"]["Referee"]
    for name in ("Claim","Tight"):
        assert not scan["Referee.Source."+name]["THG"]
        assert scan["Referee.Source."+name.lower()+"_checked"]["THG"]==["THG.textbook"]
    proof=txt("results/types-final.txt")
    for ref,goal in [("original_checked","Conjecture3"),("sharp_checked","Sharp"),
                     ("all_checked","AllCases"),("Source.claim_checked","Source.Claim"),
                     ("Source.tight_checked","Source.Tight")]:
        assert f"theorem Referee.{ref} : Referee.{goal}" in proof
    assert "314 declarations" in txt("results/lean-submission.txt")
    assert txt("results/lean-declarations.txt").count("depends on axioms:")==25
    cycle=txt("results/complete-cycle.txt")
    assert "Stage all passed." in cycle and "Rejected altered proof term" in cycle
    assert "All 14 audit modules compiled." in cycle and "All 4 audit modules compiled." in cycle
    assert "All 1 audit modules compiled." in cycle and "Fresh replay agrees with the published kernel log." in cycle
    assert "Checked "+str(total)+" declarations with no errors" in cycle
    assert re.search(r"SHA256 ([0-9a-f]{64})",text).group(1) in cycle
    assert "Checking negative_controls" in txt("results/replay.txt")
    assert "Checking figures" in txt("results/replay.txt")
    assert "Checking smoothing" in txt("results/replay.txt")
    assert "all regenerated JSON reports agree" in txt("results/replay.txt")
    assert result("grid")["summary"]["primal_slacks"]==170320
    assert result("algebraic")["totals"]["multipliers"]==614
    assert result("polytope")["counts"]["ordered_checks"]==31308
    assert result("smoothing")["counts"]["trajectories"]==876
    assert result("figures")["curve"]["branch_vertices"]==404
    assert result("figures")["region"]["boundary_vertices"]==246
    assert len(result("controls"))==9 and len(result("weak_data"))==5
    for key in ("locality","dual_rows","midpoint","single_edge"):
        assert "Checking "+key in txt("results/replay.txt")
    assert result("single_edge")["rectangle"]["switches_at_each_h"]
    assert result("single_edge")["interval"]["matrix_times_136"][3][1]==-141605
    assert len(result("midpoint"))==11
    loc=result("locality")["totals"]
    assert [loc[k] for k in ("checks","negative","trajectories","symbolic","largest_precision")]==[11410,672,98,16,616]
    assert result("dual_rows")["totals"]=={"switches":10,"horizon_at_least_three":6,"row_equations":96}
    source="\n".join(txt("report/"+p.name) for p in (ROOT/"report").glob("*.tex")
                     if p.name not in ("locality.tex","sparse.tex"))
    for name in ("generate_sparse","sparse","sparse_grid","sparse_controls"):
        assert "Checking "+name+"\n" in txt("results/replay.txt")
    assert [z["long_from_zero"] for z in result("sparse_weights")]==[2,3]
    sparse=result("sparse")
    assert [t["verified"] for t in sparse["certificates"]]==[17,17]
    for rec in sparse["certificates"]:
        e=rec["nonadjacent"][0][1]
        assert rec["nonadjacent"]==[[0,e],[3,1]] and e in (2,3)
        bounds=rec["bounds"]
        limits,ppm={2:(("1.02",".34","5.87","6.77","35.42"),2526),
                    3:((".82",".137","4.74","7.19","4.20"),15973)}[e]
        assert len(bounds)==17
        rows=[bounds["D"]["lower"],min(F(t["lower"]) for k,t in bounds.items()
            if k.startswith("weight_"))]+[bounds["minor_"+str(i)]["lower"] for i in range(1,4)]
        assert all(F(x)>F(y) for x,y in zip(rows,limits,strict=True))
        assert max(t["tail_ppm_upper"] for t in bounds.values())==ppm
        for t in bounds.values():
            center=F(t["center"])
            tail=F(t["tail"])
            assert center-tail==F(t["lower"]) and 0<=tail*10**6<=ppm*center
    assert result("sparse_grid")==[dict(endpoint=t,nodes=225,
        strict_scalar_coefficients=3150,positive_definite_coefficient_matrices=225) for t in (2,3)]
    controls=result("sparse_controls")
    expected={"arrow":"support","directed":"balance","symmetric":"kernel",
              "indefinite_2":"minor_2","indefinite_3":"minor_3"}
    assert controls.keys()==expected.keys()
    for k,v in expected.items():
        assert controls[k]["centered"]==controls[k]["grid"]==v
    assert F(controls["indefinite_2"]["det_at_21_26_and_half"])<0
    assert F(controls["indefinite_3"]["det_at_21_26_and_half"])<-21
    note=txt("report/locality.tex")+"\n"+txt("report/sparse.tex")
    assert "\\input{sparse.tex}" in note and "6,300" in note and "450" in note
    assert "11,410" in note and "96 scalar row" in note
    assert len(re.findall(r"\\pg\{",note))==12
    assert (ROOT/"report/locality.pdf").read_bytes().startswith(b"%PDF-")
    assert f"{total:,} declarations" in source
    assert not re.search(r"XYZ|RECHECK|COUNT|undefined reference|TODO|\?\?",source+note)
    assert len(re.findall(r"\\pg\{",source))==18
    assert (ROOT/"report/referee.pdf").read_bytes().startswith(b"%PDF-")
    for goal in re.findall(r"\]\(([^()\n]+)\)",txt("README.md")+"\n"+txt("target.md")):
        if "://" not in goal:
            dest=goal.split("#")[0]
            assert (ROOT/dest).is_file(),goal
            if "#L" in goal:
                line=int(goal.split("#L")[1])
                assert txt(dest).splitlines()[line-1].strip(),(dest,line)
    for i,spec in [(18,"def Referee.Source.Smooth"),(42,"def Referee.Source.rhs"),
                   (57,"def Referee.Source.Claim"), (73,"def Referee.Source.Outcomes"),
                   (95,"def Referee.Source.Tight"),(103,"theorem Referee.Source.claim_checked"),
                   (105,"theorem Referee.Source.tight_checked"),
                   (122,"theorem Referee.printed"),(142,"theorem THG.textbook")]:
        assert compiled.splitlines()[i-1].startswith(spec),(i,spec)
    print("Source hashes, named targets, audit logs, README links and report counts agree.")


if __name__=="__main__":
    main()
