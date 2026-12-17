"""Try deliberate errors in the arithmetic and neighbourhood records."""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copyfile
from subprocess import run
from sys import argv
import os

engine,mod=(str(Path(x).resolve(strict=True)) for x in argv[1:])
count=0
def bad(label,msg,cmd,old,changed):
    global count
    with TemporaryDirectory(dir=Path.cwd()) as tmp:
        work=Path(tmp)/'case'
        work.mkdir()
        for file in old:
            (work/file).parent.mkdir(exist_ok=True,parents=True)
            copyfile(file,work/file)
        for file,data in changed.items():
            (work/file).parent.mkdir(exist_ok=True,parents=True)
            (work/file).write_text(data,encoding='ascii')
        outcome=run(cmd,cwd=work,capture_output=True,text=True,env=dict(os.environ,THREADS='1'))
        if not outcome.returncode or msg not in outcome.stderr:
            raise ArithmeticError((label,msg,outcome.stdout[-350:],outcome.stderr[-500:]))
        count+=1
        print('rejected',label,flush=True)

terms=Path('state117.txt').read_text().splitlines()
mods=Path('state117.mod').read_text().splitlines()
def probe(name,why,cert,graphs=terms):
    bad(name,why,[mod,'117'],[],{'state117.txt':'\n'.join(graphs),'state117.mod':'\n'.join(cert)})
probe('repeated labelled graph','duplicate conclusion',mods,terms+[terms[0]])
probe('missing arithmetic certificate','missing arithmetic obstruction',mods[1:])
probe('repeated arithmetic certificate','unexpected row',mods+[mods[0]])
def edit(name,why,idx,value):
    row=mods[0].split()
    row[idx]=str(value)
    probe(name,why,[' '.join(row),*mods[1:]])
r=mods[0].split()
edit('wrong exact determinant','determinant mismatch',0,int(r[0])+1)
edit('composite modulus','invalid modulus',1,9)
edit('wrong residue','wrong residue',2,int(r[2])+1)
edit('misassigned leaf','unexpected row',4,0 if int(r[4]) else 1)
p=int(r[1])
square=next(t for t in range(3,101) if all(t%h for h in range(2,t)) and
            any(j*j%t==int(r[0])%t for j in range(t)))
r[1:3]=[str(square),str(int(r[0])%square)]
probe('square residue','square residue',[' '.join(r),*mods[1:]])
f=Path('state15.counts').read_text().splitlines()
base=['../r35.txt','../regular/r44_11.g6']
def lose(name,why,counts,leaves=''):
    bad(name,why,[engine,'15'],base,{'state15.counts':'\n'.join(counts),'state15.txt':leaves})
lose('missing eligible private graph','omitted or extra D record',f[1:])
lose('repeated eligible private graph','duplicate D record',f+[f[0]])
lose('duplicate leaf','duplicate labelled graph',f,'\n'.join([terms[0]]*2))
k=next(i for i,s in enumerate(f) if '-' not in s)
lose('false pruning at the root','missing C counters',[f[k].split()[0]+' -']+f[:k]+f[k+1:])
parts=f[k].split()
parts[1]='999999999,0,0'
lose('wrong visit count','m 15 C ',[' '.join(parts)]+f[:k]+f[k+1:])
bad('invalid group','legal.contains',[engine,'4'],[],{})
raw=Path('../r35.txt').read_text().splitlines()
i=next(i for i,s in enumerate(raw) if s.startswith('10 '))
bad('omitted common graph','assertion',[engine,'15'],[],{'../r35.txt':'\n'.join(raw[:i]+raw[i+1:])})
bad('repeated common graph','duplicate part',[engine,'15'],[],{'../r35.txt':'\n'.join(raw+[raw[i]])})
print('VERIFIED',count,'negative controls for the conference computation')
