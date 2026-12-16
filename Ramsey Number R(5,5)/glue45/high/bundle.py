"""Create a reproducible, explicitly allow-listed proof archive and test extraction."""
from pathlib import Path
from hashlib import sha256
import zipfile,sys

root=Path(__file__).resolve().parent.parent.parent
glue=root/"glue45"
release=glue/"release"
release.mkdir(exist_ok=True)
files=sorted("glue45/"+file for file in (
    "incidence.tex output/pdf/incidence.pdf output/pdf/conference.pdf conference.tex "
    "regular/multiple/graph.rs"
).split())
files.extend("glue45/regular/incidence/"+file for file in (
    "README.md coefficients.txt verify.rs recheck.py integer.log recheck.log challenge.py challenge.log bundle.py"
).split())
files.extend("glue45/"+f for f in "ceiling.tex output/pdf/ceiling.pdf base.hpp census.cpp r35.txt".split())
files.extend("glue45/high/"+f for f in (
    "README.md bundle.py replay.ps1 verify.rs catalog.rs links.rs parts.txt "
    "generate.cpp local.hpp privates.cpp privates.txt generate.log checked.log "
    "Triangle.lean Triangle.log challenge.py challenge.log"
).split())
files.extend(f"glue45/high/p{n}_{k}.proof" for n in (20,21) for k in range(10,14))
files.sort()
digest=lambda b:sha256(b).hexdigest()
manifest="".join(f"{digest((root/f).read_bytes())}  {f}\n" for f in files).encode("ascii")
name="ceiling-replay.zip"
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
        temp=glue/"tmp"/"ceiling-unpacked"
        temp.mkdir(exist_ok=True)
        zf.extractall(temp)
        for entry in manifest.decode().splitlines():
            h,f=entry.split("  ")
            if digest((temp/f).read_bytes())!=h:raise ValueError(f)
(release/(name+".files")).write_bytes(manifest)
check=digest((release/name).read_bytes())
(release/(name+".sha256")).write_bytes(f"{check}  {name}\n".encode())
print("Verified",len(files),"archive entries,", (release/name).stat().st_size,"bytes, SHA-256",check)
