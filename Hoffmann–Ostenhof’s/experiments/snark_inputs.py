"""Fetch weak snarks used for the insertion experiment, with normalized hashes."""
from hashlib import sha256
from pathlib import Path
import gzip, urllib.request

ROOT='https://houseofgraphs.org/data/snarks/'
COUNT={24:155,26:1297,28:12517,30:139854}
def main():
    tmp=Path('tmp')
    tmp.mkdir(exist_ok=True)
    manifest=Path('data/snark_inputs.txt')
    rows=[]
    for n,count in COUNT.items():
        name=f'Generated_graphs.{n}.04.sn.cyc4.g6'+('.gz' if n>=30 else '')
        path=tmp/name
        if not path.exists():
            with urllib.request.urlopen(ROOT+name,timeout=150) as f:
                path.write_bytes(f.read())
        b=path.read_bytes()
        if name.endswith('.gz'):b=gzip.decompress(b)
        b=b.replace(b'\r\n',b'\n')
        if b.count(b'\n')!=count or not all(x[0]==n+63 for x in b.splitlines()):
            raise ValueError(name)
        row=f'{name} {count} {sha256(b).hexdigest()}'
        print(row,flush=True)
        rows.append(row)
        path=tmp/f'snark{n}.g6'
        path.write_bytes(b)
    expected='\n'.join(rows)+'\n'
    if manifest.exists():
        if manifest.read_text()!=expected:raise ValueError('digest mismatch')
    else:manifest.write_bytes(expected.encode('ascii'))

if __name__=='__main__':main()
