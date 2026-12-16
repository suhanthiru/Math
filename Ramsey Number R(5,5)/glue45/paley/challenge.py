"""Reject damaged class tables, partial trees and coverage claims.
Use only private, temporary files underneath the working directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sys import argv
import os

v=Path(argv[1]).resolve(strict=True)
cross=Path(argv[2]).resolve(strict=True)
report=0
def test(name,program,parts,files,expected):
    global report
    with TemporaryDirectory(dir=Path.cwd()) as tmp:
        for k,s in files.items():(Path(tmp)/k).write_text(s,encoding="ascii")
        a=run([str(program),*parts],cwd=tmp,env=dict(os.environ,THREADS='1'),
              capture_output=True,text=True)
        if a.returncode==0 or expected not in a.stderr:
            raise ValueError((name,a.returncode,a.stdout[-500:],a.stderr[-800:]))
        report+=1
        print(name,'rejected',expected,flush=True)
cert=Path('all.cert').read_text()
export=Path('all.g6').read_text()
def one(name,why,c=cert,g=export):
    test(name,v,[],{'all.cert':c,'all.g6':g},why)
one('missing obstruction','coverage at',c=cert.replace('N 7 112546\n',''))
one('duplicate obstruction','duplicate rejection',c=cert+'N 4 63\n')
one('bad graph6','graph6 mismatch',g='!'+export[1:])
one('wrong contact','blue four in witness',c='Y 1 0 131071\n'+cert.split('\n',1)[1])

def sample(file,size):
    with open(file) as f:
        for row in f:
            prefix,proof=row.strip().rsplit(' ',1)
            if len(proof)>=3*size:return prefix+' ',proof
    raise RuntimeError('missing nontrivial sample')
a,t=sample("diamond.trees",2)
b,u=sample("doneD.all",3)
def edge(name,why,local='',whole=''):
    test(name,cross,['tiny.trees','4/31=tiny.all'],{'tiny.trees':local,'tiny.all':whole},why)
edge('missing local child','missing child',local=a+t[:-2])
edge('local split out of range','illegal split',local=a+'fe'+t[2:])
edge('unfinished local search','leaf without contradiction',local=a+'ff')
edge('uncovered word','uncovered alignment')
edge('missing whole child','missing child',whole=b+u[:-3])
edge('whole split out of range','illegal split',whole=b+'ffe'+u[3:])
edge('unsupported whole leaf','leaf without contradiction',whole=b+'fff')
edge('extra whole node','trailing proof nodes',whole=b+u+'fff')
print('VERIFIED',report,'negative controls')
