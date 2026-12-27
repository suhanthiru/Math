"""Compare stored outputs with a second execution in a separate project subfolder."""
import csv
import hashlib
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parent

def digest(p):
    with p.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('copy',type=Path)
    ap.add_argument('--partial',action='store_true',help='Inspect files present so far, no ledger')
    opts = ap.parse_args()
    other = opts.copy.resolve()
    if not other.is_relative_to(ROOT) or other==ROOT:
        raise ValueError('Use a separate rebuild folder under the project root.')
    paths = sorted(p.relative_to(ROOT) for folder in ('logs','tables','figures','output/pdf')
                   for p in (ROOT/folder).rglob('*') if p.is_file())
    rows = []
    for p in paths:
        if not (other/p).exists() and opts.partial:
            continue
        a,b = digest(ROOT/p),digest(other/p)
        rows.append(dict(path=p.as_posix(),size=(ROOT/p).stat().st_size,original=a,rebuild=b,equal=int(a==b)))
    bad = [r['path'] for r in rows if not r['equal']]
    print('Byte-identical:',len(rows)-len(bad),'of',len(rows),'checked,',len(paths),'expected.')
    if bad:
        raise ValueError(bad)
    if not opts.partial:
        (ROOT/'audit').mkdir(exist_ok=True)
        with (ROOT/'audit'/'rebuild.csv').open('w',encoding='utf8',newline='') as f:
            writer = csv.DictWriter(f,fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)

if __name__=='__main__':
    main()
