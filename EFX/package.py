"""Build and audit a shareable archive. No binaries, correspondence or environments."""
from pathlib import Path
import csv, gzip, hashlib, json, re, zipfile
from extension import bases, path

out=Path("output/efx-replay.zip")
out.parent.mkdir(exist_ok=True)
roots=['README.md','four_agents.tex','output/pdf/four_agents.pdf','Lifting.lean',
       'generate.rs','requirements.txt','manifest.tsv']
files=set(map(Path,roots)) | set(Path('.').glob('*.py'))
for sub in ['atashbar','baseline','independent','extension','logs','search',
            *(f'certs{n}' for n in range(4,21))]:
    files.update(p for p in Path(sub).iterdir() if p.is_file() and
                 (p.suffix in {'.gz','.log','.json','.jsonl','.md','.py','.tsv','.txt'} or p.name=='LICENSE'))
with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
    for f in sorted(files):
        if f.is_symlink() or not f.resolve().is_relative_to(Path.cwd().resolve()):
            raise ValueError(f)
        z.write(f,f.as_posix())

def need(cond):
    if not cond: raise ValueError("Archive integrity failure")

with zipfile.ZipFile(out) as z:
    need(z.testzip() is None)
    need(set(z.namelist())=={p.as_posix() for p in files})
    for f in files: need(z.read(f.as_posix())==f.read_bytes())
    entries=list(csv.DictReader(z.read("manifest.tsv").decode().splitlines(),delimiter="\t"))
    need(len(entries)==236)
    for r in entries:
        raw=gzip.decompress(z.read(r['certificate']))
        need(hashlib.sha256(raw).hexdigest()==r['sha256_decompressed'])
    ext=z.read('logs/extended_check.log').decode().splitlines()
    need(len(ext)==79 and len(list(bases()))==78)
    for m,line in zip(bases(),ext[:-1],strict=True):
        raw=gzip.decompress(z.read(path(m).as_posix()))
        need(line.startswith(str(m)+' ') and line.split()[-1]==hashlib.sha256(raw).hexdigest())
    need(len(json.loads(z.read('baseline/tenpaired.json')))==170)
    for f in files:
        if f.suffix=='.md':
            for ref in re.findall(r'\]\(([^)]*)\)',z.read(f.as_posix()).decode()):
                if not ref.startswith('https://'):
                    need((f.parent/ref).as_posix() in z.namelist())
print(f"PASS {len(files)} files, 236 full trees, 78 extension trees, 170 paired allocations")
print(out, out.stat().st_size, "bytes",hashlib.sha256(out.read_bytes()).hexdigest())
