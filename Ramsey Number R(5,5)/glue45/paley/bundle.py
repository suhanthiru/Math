"""Create a reproducible, explicitly allow-listed proof archive and test extraction."""
from pathlib import Path
from hashlib import sha256
import zipfile,sys

root=Path(__file__).resolve().parent.parent.parent
glue=root/"glue45"
release=glue/"release"
release.mkdir(exist_ok=True)
files=["glue45/"+file for file in (
    "paleycase.tex output/pdf/paleycase.pdf base.hpp form.hpp tree.hpp common.rs"
).split()]
files.extend("glue45/paley/"+file for file in (
    "README.md replay.ps1 bundle.py all.cert all.g6 verify7.rs local17.rs "
    "verify7.log general.rs rectangle2.rs localboards.rs partial.rs diamond.trees doneD.all auditD.log "
    "challenge.py challenge.log Rectangle.lean Rectangle.log "
    "p17.hpp subset.cpp orbits.cpp sharp.cpp "
    "again7.py fours.py minimal.py collect.py"
).split())
files.sort()
digest=lambda b:sha256(b).hexdigest()
manifest="".join(f"{digest((root/f).read_bytes())}  {f}\n" for f in files).encode("ascii")
name="paley-replay.zip"
with zipfile.ZipFile(release/name,"w",compression=zipfile.ZIP_DEFLATED) as zf:
    for f in files+["SHA256SUMS"]:
        z=zipfile.ZipInfo(f,(2026,12,16,0,0,0))
        z.external_attr=0o100644<<16
        raw=manifest if f=="SHA256SUMS" else (root/f).read_bytes()
        zf.writestr(z,raw,compress_type=zipfile.ZIP_DEFLATED,compresslevel=6)
with zipfile.ZipFile(release/name) as zf:
    if zf.namelist()!=files+["SHA256SUMS"]:raise ValueError("file list changed")
    for entry in zf.read("SHA256SUMS").decode().splitlines():
        h,f=entry.split("  ")
        if digest(zf.read(f))!=h:raise ValueError(f)
    if "--extract-test" in sys.argv:
        # Every member was written here from a fixed list of relative paths.
        temp=glue/"tmp"/"paley-unpacked"
        temp.mkdir(exist_ok=True)
        zf.extractall(temp)
        for entry in manifest.decode().splitlines():
            h,f=entry.split("  ")
            if digest((temp/f).read_bytes())!=h:raise ValueError(f)
(release/(name+".files")).write_bytes(manifest)
check=digest((release/name).read_bytes())
(release/(name+".sha256")).write_bytes(f"{check}  {name}\n".encode())
print("Verified",len(files),"archive entries,", (release/name).stat().st_size,"bytes, SHA-256",check)
