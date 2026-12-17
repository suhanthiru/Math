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
files.extend("glue45/"+x for x in ("cross3.tex","output/pdf/cross3.pdf"))
files.extend("glue45/paley/"+x for x in (
    "CROSS3.md replay3.ps1 bundle3.py plan3.py challenge3.py challenge3.log "
    "checkorbits.rs block16.rs domain.rs r44_16.g6 "
    "joins.cpp whole.cpp sidemix.cpp dualwhole.cpp orbs7.cpp mix7.hpp mix7.cpp invent.rs "
    "checked104099.log checked104052.log orbit39598.log "
    "pass15.log pass25.log pass35.log pass41.log pass46.log pass68.log "
    "testA.log"
).split())
files += [f"glue45/paley/proof{i}.trees" for i in (15,25,35,36,41,46,68,69,84)]
files += [f"glue45/paley/extra{i}.all" for i in (15,25,41,46)]
for w in (39598,104052,104099):
    files.extend(f"glue45/paley/{name}" for name in (f"dual{w}.trees",f"dual{w}.all",f"b{w}.rows"))
if len(set(files))!=len(files):raise ValueError("duplicate entry")
files.sort()
manifest="".join(f"{digest((root/f).read_bytes())}  {f}\n" for f in files).encode("ascii")
name="cross3-replay.zip"
with zipfile.ZipFile(release/name,"w",compression=zipfile.ZIP_DEFLATED) as zf:
    for f in files+["SHA256SUMS"]:
        z=zipfile.ZipInfo(f,(2026,12,17,0,0,0))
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
        temp=glue/"tmp"/"cross3-unpacked"
        temp.mkdir(exist_ok=True)
        zf.extractall(temp)
        for entry in manifest.decode().splitlines():
            h,f=entry.split("  ")
            if digest((temp/f).read_bytes())!=h:raise ValueError(f)
(release/(name+".files")).write_bytes(manifest)
check=digest((release/name).read_bytes())
(release/(name+".sha256")).write_bytes(f"{check}  {name}\n".encode())
print("Verified",len(files),"archive entries,", (release/name).stat().st_size,"bytes, SHA-256",check)
