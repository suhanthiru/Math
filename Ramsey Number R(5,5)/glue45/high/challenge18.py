"""Reject damaged proofs before reading the second proof file. Run a full replay first."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sys import argv
from struct import unpack_from,pack_into
import os

program=Path(argv[1]).resolve(strict=True)
original=Path('parts18.txt').read_bytes().splitlines()
first=bytearray(Path('b18_p20_10.proof').read_bytes())
def check(name,rows,tree,signal):
    with TemporaryDirectory(dir=Path.cwd()) as tmp:
        p=Path(tmp)
        (p/'parts18.txt').write_bytes(b'\n'.join(rows)+b'\n')
        (p/'b18_p20_10.proof').write_bytes(tree)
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

secondary=Path(argv[2]).resolve(strict=True)
gram=Path("rate5.cert").read_text().splitlines()
choice=Path("choices.cert").read_text().splitlines()
stars=Path("discovery18.txt").read_bytes()
def fault(name,signal,c=choice,g=gram):
    with TemporaryDirectory(dir=Path.cwd()) as tmp:
        p=Path(tmp)
        (p/'discovery18.txt').write_bytes(stars)
        (p/'rate5.cert').write_text('\n'.join(g)+'\n')
        (p/'choices.cert').write_text('\n'.join(c)+'\n')
        r=run([str(secondary)],cwd=tmp,text=True,capture_output=True)
        if not r.returncode or 'VERIFIED' in r.stdout or signal not in r.stderr:
            raise RuntimeError((name,r.returncode,r.stdout,r.stderr))
        print(name,'rejected',signal,flush=True)

bad=gram.copy()
bad[0]='G '+' '.join(bad[0].split()[:0:-1])
fault('reverse Gram graph','wrong Gram graph',g=bad)
bad=gram.copy()
bad[2]='-1 '+' '.join(bad[2].split()[1:])
fault('invalid vector weight','invalid weight',g=bad)
bad=gram.copy()
for j,s in enumerate(gram):
    if not s.startswith(('G ','W ')):bad[j]='1 '+' '.join(['0']*22)
fault('remove all Gram information','Gram gap',g=bad)
bad=choice.copy()
bad[0]='W '+' '.join(['0']*3+['-1']+['0']*10)
fault('negative multiplier','negative multiplier',c=bad)
fault('duplicate case','duplicate case',c=choice+[choice[-1]])
fault('incomplete coverage','uncovered (',c=choice[:-1])
bad=['W '+' '.join(['0']*14) if s.startswith('W ') else s for s in choice]
fault('erase multiplier','nonpositive gap',c=bad)
print('All fourteen negative controls passed')
