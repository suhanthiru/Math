"""Build the independent review against a fresh copy of the submission.

Run this script in any working directory. Supply only absolute paths to
external libraries through LEAN_PATH. The independent statement modules cannot see THG.
"""
import os
import sys
import argparse
import subprocess
import hashlib
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("project",type=Path, help="directory containing fresh THG.olean and THG/")
    ap.add_argument("out",type=Path, help="new directory for audit .olean files")
    ap.add_argument("--extras",action="store_true",help="include supplementary checks")
    ap.add_argument("--gap",action="store_true",help="compile the self-contained four-file proximal audit only")
    ap.add_argument("--source",action="store_true",help="add direct WithTop statements and proofs")
    ap.add_argument("--kink",action="store_true",help="build only the regularity test")
    a=ap.parse_args()
    if a.kink and (a.source or a.gap or a.extras):
        ap.error("--kink is a separate compilation")
    if a.gap and a.source:
        ap.error("--gap builds only the four proximal modules")
    a.out=a.out.resolve()
    a.project=a.project.resolve()
    assert (a.project/"THG.olean").is_file()
    a.out.mkdir(parents=True,exist_ok=False)
    std=Path(__file__).resolve().parent.parent/"lean"
    env=os.environ.copy()
    env.pop("LEAN_SRC_PATH",None)
    items=[Path(s) for s in env["LEAN_PATH"].split(os.pathsep) if s]
    for p in items:
        assert p.is_absolute() and not (p/"THG").exists() and not (p/"THG.olean").exists()
        assert not any(p.glob("Audit*.olean"))
    cmd=["lean","--version"]
    version=subprocess.check_output(cmd,encoding="utf-8")
    assert "4.24.0" in version
    print(version.strip(),flush=True)
    modules=["AuditTarget","AuditDomain","AuditEquiv","AuditRate","AuditSolution","AuditFull"]
    if a.source:
        modules.insert(4,"AuditSource")
        modules.append("AuditSourceProof")
    if a.extras:
        modules.extend(["EdgeWitness","AuditHistory","AuditPrimitive","AuditRetention","AuditProx","AuditGeometry"])
    if a.gap:
        modules=["AuditBoundary","AuditGap","AuditGapSharp","AuditGapSwitch"]
    if a.kink:
        modules=["AuditKink"]
    for index,name in enumerate(modules):
        standalone = (not a.gap and not a.kink and index<4) or name in ["AuditSource","EdgeWitness","AuditGeometry"]
        src=std/(name+".lean")
        raw=src.read_bytes()
        lines=raw.decode("utf-8-sig").splitlines()
        imports=[s.split()[1] for s in lines if s.startswith("import ")]
        if standalone:
            assert all(m.startswith("Mathlib.") or m in modules[:index] for m in imports)
        roots=[a.out]+items+([a.project] if not standalone else [])
        env["LEAN_PATH"]=os.pathsep.join(str(p) for p in roots)
        print(name,hashlib.sha256(raw).hexdigest(),
              "with THG" if not standalone else "without THG",flush=True)
        result=subprocess.run(["lean","-o",str(a.out/(name+".olean")),src.name],
                              cwd=std,env=env,encoding="utf-8",capture_output=True)
        if result.returncode:
            print(result.stdout,result.stderr)
            raise RuntimeError(name)
        for t in result.stdout.splitlines():
            print(t)
            assert t.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]"),t
        assert not result.stderr
        assert result.stdout.count("depends on axioms")==sum(s.startswith("#print axioms") for s in lines)
    print(f"All {len(modules)} audit modules compiled.",flush=True)


if __name__=="__main__":
    main()
