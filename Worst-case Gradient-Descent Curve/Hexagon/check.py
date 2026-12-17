"""Run from the project root after the final three pdfLaTeX passes."""
from pathlib import Path
from hashlib import sha256
import json, re, runpy, zipfile
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
h=Path('Hexagon')
build=h/'build'
z=h/'THG-Hexagon.zip'
pdf=Path('output/pdf/THG-Hexagon.pdf')
def digest(p):
    return sha256(p.read_bytes()).hexdigest()
with zipfile.ZipFile(z) as f:
    assert f.namelist()==['main.tex'] and f.testzip() is None
    raw=f.read('main.tex')
assert raw==(build/'main.tex').read_bytes()
assert pdf.read_bytes()==(build/'main.pdf').read_bytes()
s=raw.decode()
assert not re.search(r'\\(input|include|write18|includegraphics)\b',s)
m=json.loads((h/'metadata.json').read_text())
assert m['provenance'] in s and m['title'] in s
assert m['authors'][0]['orcid'] in s and m['license'] in s
assert m['humanUnderstanding']=='none'
assert all(m[k] is True for k in ['correctnessConfirmed','communityInterestConfirmed','citationsConfirmed','rightsConfirmed'])
log=(build/'main.log').read_text(errors='replace')
assert not re.search(r'Overfull|undefined references|LaTeX Warning|^!',log,re.M)
pages=(build/'pages.txt').read_text(encoding='utf8').split('\f')
assert '??' not in ''.join(pages)
print('Page lengths', [len(p) for p in pages if p.strip()])
assert 'Suhanraj Thirumal' in pages[0] and 'The worst-case final gradient norm' in pages[0]
assert 'Finite smoothness and the effective domain' in ''.join(pages)
print('Source, declarations and local PDF checks passed.')
d=runpy.run_path('output/check_audit.py')
# The original frozen checker predates the 202-file research bundle.
key,_,_,directory=d['ZIP'][0]
data=d['archive']((key,202,'a402e3e5fba86ea27cb77ac90e0f223c38839dc4130f08bba0926b57c9799dbe',directory),False)
for n,b in data.items():
    c=Path(n).read_bytes()
    if c!=b:
        assert n=='lean/THG/Textbook.lean' and c.replace(b'\r\n',b'\n')==b.replace(b'\r\n',b'\n'),n
        print(n,'line endings only')
a,b=[d['archive'](z0,False) for z0 in d['ZIP'][1:]]
d['compare_statements'](a,b)
d['streams']()
assert '33 exact primal/dual pairs passed' in (h/'replay.log').read_text()
assert '16 rational certificates passed' in (h/'rational_check.log').read_text()
kernel=(h/'kernel.log').read_text(encoding='utf-8-sig')
assert 'Kernel replay complete.' in kernel and 'THG.textbook passed' in kernel
print(kernel.count(' passed '),'claims in the separate kernel replay log')
files=[z,h/'metadata.json',build/'main.tex',pdf,h/'kernel.log']
(h/'SHA256SUMS').write_text(''.join(digest(p)+'  '+p.as_posix()+'\n' for p in files))
print('Local checks complete. Remote preview and submission are separate.')
