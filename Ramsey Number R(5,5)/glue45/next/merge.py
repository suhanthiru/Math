"""Combine the untrusted per-type proof files after the C++ job finishes."""
from pathlib import Path
import sys
root=Path(sys.argv[1])
def gather(ext):
    for i in range(1,512):
        with (root /f"s{i}.{ext}").open("rb") as file:
            for row in file:
                yield row.rstrip(b"\r\n")
trees=set()
n=0
for row in gather("trees"):
    n+=1
    trees.add(row)
print("input trees",n,"unique",len(trees))
with Path("pair.trees").open("wb") as out:
    for row in sorted(trees):
        out.write(row+b"\n")
with Path("residue.txt").open("wb") as out:
    for row in gather("open"):
        out.write(row+b"\n")
