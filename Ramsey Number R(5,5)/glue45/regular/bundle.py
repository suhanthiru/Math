"""Build and re-read the conference replay Zip64 archive. No private drafts or binaries."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZIP_DEFLATED, ZipInfo
import sys

base = Path(__file__).resolve().parent.parent
cwd = base / 'regular'
out = base / 'release'
out.mkdir(exist_ok=True)
files = [base / 'conference.tex',base / 'output/pdf/conference.pdf']
files += [cwd / n for n in ['bundle.py','README.md','replay.ps1','Moments.lean','Moments.log']]
files += [cwd / 'single' / n for n in ['generate.cpp','verify.rs','shapes.rs','single.cert',
    'challenge.py','challenge.log','first.log','checked.log']]
files += [cwd / 'multiple' / n for n in ['generate.cpp','verify.rs','census.rs','graph.rs',
    'triple.rows','challenge.py','challenge.log','trial.log','main.log','verification.log']]
proofs = [cwd / 'multiple' / f'triple.{n}.proof' for n in
          [0,125,250]+[375+1845*i for i in range(10)]]
assert sum(x.stat().st_size for x in proofs)==2320521224
assert (cwd / 'single' / 'single.cert').stat().st_size==34438466
files.extend(proofs)
def copy_digest(reader,writer=None):
    h=sha256()
    while data:=reader.read(1<<20):
        h.update(data)
        if writer is not None: writer.write(data)
    return h.hexdigest()

archive = out / 'conference-replay.zip'
manifest={}
with ZipFile(archive, 'w', compression=ZIP_DEFLATED, compresslevel=2, allowZip64=True) as z:
    for p in files:
        name=p.relative_to(base).as_posix()
        with p.open('rb') as inp,z.open(name,'w',force_zip64=True) as dst:
            manifest[name]=copy_digest(inp,dst)
        if name.endswith('.proof'):print(name,p.stat().st_size,flush=True)
    lines=''.join(f'{v}  {n}\n' for n,v in manifest.items())
    z.writestr('SHA256SUMS',lines)
with ZipFile(archive) as z:
    assert set(z.namelist())==set(manifest)|{'SHA256SUMS'}
    assert z.read('SHA256SUMS')==lines.encode('ascii')
    for n,v in manifest.items():
        with z.open(n,'r') as f:
            if copy_digest(f)!=v:raise RuntimeError('corrupt file '+n)
with archive.open('rb') as f: digest=copy_digest(f)
out.joinpath('conference-replay.zip.sha256').write_text(
    f'{digest}  {archive.name}\n',encoding='ascii')
print('re-read all entries',len(files),archive.stat().st_size,digest,flush=True)
