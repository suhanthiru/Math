"""Assemble portable sources, inputs and replay logs without local build products."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZIP_DEFLATED
import json
if not __debug__:raise RuntimeError('Assertions required')
paths=set()
for name in [
    'README.md','note.tex','replay.tex','curvature.tex','output/pdf/note.pdf',
    'baseline.py','october.py','october_slack.py','verify.py','candidate.json',
    'refine.py','search.py','bundle.py','final-replay.log','discovery/refine2.log',
    'jeong/NOTICE','jeong/LICENSE','jeong/certificate/K4_turan_order7_certificate.json',
    'october/near.tsv','october/baseline.log','october/slack.log','october/recheck.summary.json',
    'correia/record.json','correia/turan-tetrahedron-0557305-sources.tar.gz'
]:
    assert Path(name).is_file(),name
    paths.add(name)
for sub,suffixes in [
    ('split','.md .tex .cjs .py .gz .log'),
    ('correia','.py .tex .log .rs .md'),
    ('lean','.lean .log .tex .ps1 .md')
]:
    for p in Path(sub).iterdir():
        if p.is_file() and p.suffix in suffixes.split() and p.name!='hessian.log':
            paths.add(p.as_posix())
assert len(json.loads(Path('candidate.json').read_bytes())['hessian'])==544
assert 'PASS' in Path('final-replay.log').read_text()
assert 'PASS' in Path('split/classify.log').read_text()
assert 'bound_cuts' in Path('lean/rechecked.log').read_text()
out='tetrahedron-replay.zip'
with ZipFile(out,'w',compression=ZIP_DEFLATED,compresslevel=7) as z:
    hashes=[]
    for name in sorted(paths):
        b=Path(name).read_bytes()
        hashes.append(sha256(b).hexdigest()+'  '+name+'\n')
        z.writestr(name,b)
    z.writestr('SHA256SUMS',''.join(hashes))
with ZipFile(out) as z:
    assert z.testzip() is None and len(z.namelist())==len(paths)+1
    for row in z.read('SHA256SUMS').decode().splitlines():
        digest,name=row.split('  ')
        assert digest==sha256(z.read(name)).hexdigest()
print(len(paths),'files, all verified.',Path(out).stat().st_size,'bytes.')
print(sha256(Path(out).read_bytes()).hexdigest(),out)
