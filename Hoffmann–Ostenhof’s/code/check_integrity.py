"""Check SHA256SUMS in an unpacked supplement or next to the archives."""
from hashlib import sha256
from pathlib import Path
import argparse

def verify(index):
    index=index.resolve()
    root=index.parent
    seen=set()
    for line in index.read_text(encoding='ascii').splitlines():
        digest,rel=line.split('  ',1)
        file=(root/rel).resolve()
        if not file.is_relative_to(root) or file in seen:raise ValueError(rel)
        seen.add(file)
        h=sha256()
        with file.open('rb') as stream:
            for block in iter(lambda:stream.read(1<<20),b''):h.update(block)
        if h.hexdigest()!=digest:raise ValueError('SHA-256 mismatch: '+rel)
    if not seen:raise ValueError('empty manifest')
    print('SHA-256 matched for',len(seen),'files.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('index',type=Path,nargs='?',default=Path('SHA256SUMS'))
    verify(parser.parse_args().index)
