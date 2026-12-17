"""Check every distributed byte listed in SHA256SUMS, including the proof inputs.
This is an integrity test. Run the proof checker separately.
"""
from pathlib import Path
import hashlib

def verify():
    base=Path(__file__).resolve().parent
    paths=set()
    for line in (base/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        code,name=line.split('  ',1)
        f=(base/name).resolve()
        if not f.is_relative_to(base) or f in paths or len(code)!=64:
            raise ValueError('Bad manifest path')
        paths.add(f)
        with f.open('rb') as src:
            if hashlib.file_digest(src,'sha256').hexdigest()!=code:
                raise ValueError('Mismatched digest for '+name)
    print('Verified',len(paths),'distributed files.')

if __name__=='__main__':
    verify()
