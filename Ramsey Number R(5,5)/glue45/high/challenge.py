"""Reject damaged proofs before reading the second proof file. Run a full replay first."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sys import argv
from struct import unpack_from,pack_into
import os

program=Path(argv[1]).resolve(strict=True)
original=Path('parts.txt').read_bytes().splitlines()
first=bytearray(Path('p20_10.proof').read_bytes())
def check(name,rows,tree,signal):
    with TemporaryDirectory(dir=Path.cwd()) as tmp:
        p=Path(tmp)
        (p/'parts.txt').write_bytes(b'\n'.join(rows)+b'\n')
        (p/'p20_10.proof').write_bytes(tree)
        r=run([str(program)],cwd=tmp,env=dict(os.environ,THREADS='1'),text=True,capture_output=True)
        if not r.returncode or 'VERIFIED' in r.stdout or signal not in r.stderr:
            raise RuntimeError((name,r.returncode,r.stdout,r.stderr))
        print(name,'rejected',signal,flush=True)

ind=next(i for i,x in enumerate(original) if x.startswith(b'D 6 '))
check('delete common representative',original[1:],first,'missing part')
check('delete private representative',original[:ind]+original[ind+1:],first,'missing part')
check('duplicate representative',[original[0]]+original,first,'repeated representative')
check('append bytes',original,first+b'?','trailing bytes')
j=0
while unpack_from('<Q',first,j)[0]==0:j+=8
bad=bytearray(first);bad[j+8]=253
check('illegal branch index',original,bad,'invalid split')
bad=bytearray(first);bad[j+8]^=16
check('change a child count',original,bad,'branch count')
length=unpack_from('<Q',first,j)[0]
bad=bytearray(first);pack_into('<Q',bad,j,length-1);del bad[j+8+length-1]
check('omit last branch from a private graph',original,bad,'index out of bounds')
print('All seven negative controls passed')
