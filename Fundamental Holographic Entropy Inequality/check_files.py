#!/usr/bin/env python3
"""Check the SHA-256 inventory of an extracted T8 archive. Standard library."""
from pathlib import Path, PurePosixPath
import hashlib
import re

def check(root):
    names=set()
    for line in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        digest,sep,name=line.partition('  ')
        p=PurePosixPath(name)
        if (not sep or not re.fullmatch('[0-9a-f]{64}',digest) or name in names
                or p.is_absolute() or '..' in p.parts or ':' in name or '\\' in name):
            raise ValueError('Malformed or repeated manifest entry')
        path=root.joinpath(*p.parts)
        if not path.resolve().is_relative_to(root):
            raise ValueError('Path leaves package directory')
        with path.open('rb') as f:
            got=hashlib.file_digest(f,'sha256').hexdigest()
        if digest!=got:
            raise ValueError('SHA-256 mismatch for '+name)
        names.add(name)
    if not {'verify_t8.py','certificates/T8.bits.gz','certificates/T8_tight.json'}<=names:
        raise ValueError('Incomplete manifest')
    print('SHA-256 verified for',len(names),'files.')

if __name__=='__main__':
    check(Path(__file__).resolve().parent)
