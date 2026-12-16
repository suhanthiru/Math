"""Collect portable research files and validate every ZIP entry."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZIP_DEFLATED

root=Path(__file__).resolve().parent
items=set("README.md requirements.txt Seeds.lean seeds.py check.py lean.log reproduce.py checks.log audit_snap.py audit_snap.log note.tex bundle.py output/pdf/note.pdf".split())
for folder in ('barrier','controls','search','paired','universal'):
    for f in (root/folder).iterdir():
        if f.is_file() and not f.name.startswith(('new_', '.')):
            items.add(f.relative_to(root).as_posix())
zipfile=root/'output'/'kissing-five-research.zip'
digests={}
with ZipFile(zipfile,'w',ZIP_DEFLATED) as z:
    for item in sorted(items):
        f=root/item
        if f.is_symlink() or not f.resolve().is_relative_to(root):
            raise ValueError(item)
        b=f.read_bytes()
        if item=='audit_snap.log':
            # Omit local temporary paths from the portable transcript.
            import re
            b=re.sub(rb'ref4_verify .*?data\.json k 6',b'ref4_verify data.json k 6',b)
        z.writestr(item,b)
        digests[item]=sha256(b).hexdigest()
    z.writestr("SHA256SUMS","".join(f"{v}  {k}\n" for k,v in digests.items()))
with ZipFile(zipfile) as z:
    if z.testzip() or set(z.namelist())!=items|{'SHA256SUMS'}:raise ValueError("ZIP")
    for line in z.read('SHA256SUMS').decode().splitlines():
        digest,item=line.split('  ',1)
        if sha256(z.read(item)).hexdigest()!=digest:raise ValueError(item)
    for item in items:
        if item.endswith(('.md','.log','.txt','.py','.tex')) and b'Projects\\Math' in z.read(item):
            raise ValueError(("local path in bundle",item))
print(len(items),"files plus SHA256SUMS",zipfile.stat().st_size,"bytes")
print("ZIP digest",sha256(zipfile.read_bytes()).hexdigest())
