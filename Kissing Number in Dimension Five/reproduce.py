"""Run exact checks from the project root. See README for dependencies."""
import argparse, pathlib, subprocess, sys, os

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended",action="store_true",help="also run the published Checker 2, JS vertex enumeration and Lean seed proofs")
    opts=parser.parse_args()
    root=pathlib.Path(__file__).resolve().parent
    os.chdir(root)
    if not __debug__: raise RuntimeError("Enable assertions")
    def run(label,*args):
        print("\n##",label,flush=True)
        subprocess.run(list(args),check=True,cwd=root)
    for a in ["check.py","paired/test_verifier.py","barrier/verify.py","barrier/replay.py","paired/check_cuts.py",
              "paired/verify_pairs.py","paired/verify_pairs.py --snap",
              "paired/verify_pairs.py --extra 1/1000000","universal/block.py",
              "universal/zones.py 18","universal/rezones.py 18","universal/lean_table.py",
              "universal/cuts.py","universal/recut.py","search/audit.py","search/check.py"]:
        run(a,sys.executable,'-B',*a.split())
    if opts.extended:
        run("Nyam-Osor expanded domains",sys.executable,'-B','audit_snap.py')
        run("second vertex check","node","search/vertices.mjs")
        lean=root/"lean-4.4.0-windows"/"bin"/"lean.exe"
        r=subprocess.run([str(lean) if lean.exists() else "lean","Seeds.lean"],check=True,
                         cwd=root,text=True,encoding="utf8",stdout=subprocess.PIPE)
        print(r.stdout)
        if "sorry" in r.stdout or r.stdout.count("depends on axioms")!=4: raise ValueError("unexpected Lean output")
    print("Completed all requested replays",flush=True)
if __name__=="__main__": main()

