"""Create a reproducible, explicitly allow-listed proof archive and test extraction."""
from pathlib import Path
from hashlib import sha256
import zipfile,sys

root=Path(__file__).resolve().parent.parent
glue=root/"glue45"
release=glue/"release"
release.mkdir(exist_ok=True)
def names():
    for folder,files in [
        ("upper","r45_24.g6 shapes.csv subsets.csv partners.csv scan.js verify.js"),
        ("glue45","README.md bundle.py replay.ps1 overlap.tex output/pdf/overlap.pdf "
            "Gluing.lean lean.log common.rs boards.rs verify.rs records.rs matchings.rs "
            "challenge.py challenge.log verify.log min.trees "
            "base.hpp form.hpp tree.hpp generate.cpp generate.log"),
        ("glue45/next","verify3.rs cores.rs records8.rs match8.rs verify3.log all.trees "
            "links.hpp scan.cpp filter.hpp local.hpp full.cpp merge.py finish.cpp pack.py "
            "full.log residue.txt finish.log without-last-two.log"),
    ]:
        for f in files.split():
            yield folder+"/"+f

files=sorted(names())
digest=lambda b:sha256(b).hexdigest()
manifest="".join(f"{digest((root/f).read_bytes())}  {f}\n" for f in files).encode("ascii")
name="overlap-7-8-replay.zip"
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
        temp=glue/"tmp"/"unpacked"
        temp.mkdir(exist_ok=True)
        zf.extractall(temp)
        for entry in manifest.decode().splitlines():
            h,f=entry.split("  ")
            if digest((temp/f).read_bytes())!=h:raise ValueError(f)
(release/"SHA256SUMS").write_bytes(manifest)
check=digest((release/name).read_bytes())
(release/(name+".sha256")).write_bytes(f"{check}  {name}\n".encode())
print("Verified",len(files),"archive entries,", (release/name).stat().st_size,"bytes, SHA-256",check)
