"""Destructive tests operate only on temporary COPIES under this directory."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

base=Path(__file__).resolve().parent
exe=Path(sys.argv[1]).resolve()
db=Path(sys.argv[2]).resolve()
cert=Path(sys.argv[3]).resolve()
def reject(message, *args):
    job=run([exe,*args], capture_output=True, text=True)
    if job.returncode==0 or message not in job.stderr:
        raise RuntimeError(f"unexpected exit={job.returncode}\n{job.stdout}\n{job.stderr}")
    print(f"Rejected as expected ({message})")

lines=cert.read_text(encoding="ascii").splitlines()
leaf=next(line for line in lines if line.endswith(" ff"))
tree=next(line for line in lines if not line.endswith(" ff"))
with TemporaryDirectory(dir=base) as d:
    proof=Path(d)/"bad.trees"
    def replace(s):
        proof.write_text(s+"\n",encoding="ascii")
    replace(tree.rsplit(" ",1)[0]+" ff")
    reject("leaf is not a unit conflict","--trees",proof)
    replace(tree[:-2])
    reject("missing branch","--trees",proof)
    replace(tree.rsplit(" ",1)[0]+" feffff")
    reject("bad split","--trees",proof)
    replace(leaf+"ff")
    reject("extra proof bytes","--trees",proof)
    replace(leaf)
    fake=Path(d)/"duplicate.g6"
    fake.write_bytes(db.read_bytes().splitlines(keepends=True)[0]*2)
    reject("duplicate graph",fake,proof)
    reject("missing refutation",db,proof)
print("All six negative controls passed.")
