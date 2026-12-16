"""Build and verify the order-45 edge certificate. No outside data or executables."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZIP_DEFLATED, ZipInfo
import sys

base=Path(__file__).resolve().parents[1]
out=base/'release'
out.mkdir(exist_ok=True)
paths=(
    'seventeen.tex output/pdf/seventeen.pdf '
    'ceiling.tex output/pdf/ceiling.pdf '
    'incidence.tex output/pdf/incidence.pdf '
    'conference.tex output/pdf/conference.pdf '
    'base.hpp census.cpp r35.txt regular/multiple/graph.rs'
).split()
paths.extend('regular/incidence/'+f for f in (
    'README.md coefficients.txt verify.rs recheck.py integer.log recheck.log challenge.py challenge.log'
).split())
paths.extend('high/'+f for f in (
    'SEVENTEEN.md bundle18.py replay18.ps1 verify18.rs catalog.rs links.rs parts18.txt '
    'classify.cpp local.hpp privates.cpp privates.txt classify.log final18.log '
    'Triangle.lean Triangle.log Prices.lean Prices.log challenge18.py challenge18.log '
    'discovery18.txt low21.g6 local18.txt match18.py match18.log '
    'seventeen.rs rate5.cert choices.cert seventeen.log subsets.rs again18.py again18.log '
    'b18_p21_10.open b18_p21_11.open'
).split())
proofs=[f'high/b18_p{n}_{k}.proof' for n in (20,21) for k in range(10,14)]
if sum((base/p).stat().st_size for p in proofs)!=3497775884:raise RuntimeError('proof stream size')
paths.extend(proofs)
files=sorted('glue45/'+f for f in paths)
if len(files)!=len(set(files)):raise RuntimeError('duplicate path')
if 'VERIFIED complete classification' not in (base/'high/final18.log').read_text():raise RuntimeError('missing replay')
if len(set(s for s in (base/'high/choices.cert').read_text().splitlines() if s.startswith('W ')))!=55:
    raise RuntimeError('unexpected multipliers')

def transfer(inp,out=None):
    h=sha256()
    while block:=inp.read(1<<20):
        h.update(block)
        if out is not None:out.write(block)
    return h.hexdigest()

def entry(name):
    z=ZipInfo(name,(2026,12,16,0,0,0))
    z.compress_type=ZIP_DEFLATED
    z.create_system=3
    z.external_attr=0o100644<<16
    return z

name='seventeen-replay.zip'
package=out/name
records={}
with ZipFile(package,'w',compression=ZIP_DEFLATED,allowZip64=True) as z:
    for f in files:
        path=base.parent/f
        with path.open('rb') as inp,z.open(entry(f),'w',force_zip64=True) as dst:
            records[f]=transfer(inp,dst)
        if f.endswith('.proof'):print(f,path.stat().st_size,flush=True)
    manifest=''.join(f'{v}  {k}\n' for k,v in records.items()).encode('ascii')
    z.writestr(entry('SHA256SUMS'),manifest)
with ZipFile(package,'r') as z:
    if z.namelist()!=files+['SHA256SUMS'] or z.read('SHA256SUMS')!=manifest:
        raise RuntimeError('archive structure')
    for f,expected in records.items():
        with z.open(f) as inp:
            if transfer(inp)!=expected:raise RuntimeError(f)
    if '--extract-test' in sys.argv:
        test=base/'tmp'/'seventeen-unpacked'
        test.mkdir(exist_ok=True)
        # Only entries on the exact allowlist above.
        z.extractall(test)
        for f,expected in records.items():
            with (test/f).open('rb') as inp:
                if transfer(inp)!=expected:raise RuntimeError(f)
with package.open('rb') as f:check=transfer(f)
(out/(name+'.files')).write_bytes(manifest)
(out/(name+'.sha256')).write_bytes(f'{check}  {name}\n'.encode('ascii'))
print('Verified archive',len(files),'files',package.stat().st_size,'bytes SHA-256',check)
