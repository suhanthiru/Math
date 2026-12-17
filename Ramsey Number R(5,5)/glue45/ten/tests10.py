"""Reject errors in the low-side classification, prices and signature cover.
Run inside ten with the three verifier paths. No mutation of the release files.
"""
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
import os,sys
from shutil import copyfile

search,prices,degree=(str(Path(x).resolve(strict=True)) for x in sys.argv[1:4])
n=0
def bad(label,msg,cmd,base,files):
    global n
    with TemporaryDirectory(dir=Path.cwd()) as tmp:
        work=Path(tmp)/'case'
        work.mkdir()
        for name in base:
            parent=(work/name).parent
            parent.mkdir(exist_ok=True,parents=True)
            copyfile(name,work/name)
        for name,body in files.items():(work/name).write_text(body,encoding='ascii')
        proc=run(cmd,cwd=work,capture_output=True,env=dict(os.environ,THREADS='1'),text=True)
        if not proc.returncode or msg not in proc.stderr:
            raise ValueError((label,proc.returncode,proc.stdout[-200:],proc.stderr[-400:]))
        n+=1
        print('rejected',label,flush=True)

src=Path('degrees.cert').read_text().splitlines()
ids=[i for i,r in enumerate(src) if r.startswith('P ')]
weights=[i for i,r in enumerate(src) if r.startswith('W ')]
def profile(label,msg,k,repl):
    bad(label,msg,[degree],[],{'degrees.cert':'\n'.join(src[:k]+repl+src[k+1:])+'\n'})
i=next(j for j in ids if src[j].startswith('P 2 1 0 '))
profile('omitted oriented case','case missing',i,[])
profile('unresolved case','open or unknown case',i,['P 2 1 0 -2'])
profile('duplicate case','proof.insert',i,[src[i]]*2)
j=next(k for k in ids if int(src[k].split()[-1])>=0)
profile('false empty case','false empty case',j,[src[j].rsplit(' ',1)[0]+' -1'])
r=weights[int(src[j].split()[-1])]
profile('zero separator','no separation',r,['W'+' 0'*(len(src[r].split())-1)])
row=src[r].split();row[-1]='-1'
profile('negative multiplier','row[8..]',r,[' '.join(row)])
base=['../r35.txt','../high/privates.txt']
f=Path('regular20.counts').read_text().splitlines()
leaves=Path('regular21.txt').read_text()
def test_counts(label,msg,vals,terminals=leaves):
    bad(label,msg,[search,'20'],base,{'regular20.counts':'\n'.join(vals)+'\n','regular21.txt':terminals})
test_counts('missing D representative','omitted or extra D record',f[1:])
test_counts('duplicate D representative','duplicate D record',f+[f[0]])
test_counts('repeated leaf','duplicate labelled graph',f,leaves+leaves.splitlines()[0]+'\n')
i=next(i for i,row in enumerate(f) if '-' not in row)
row=f[i].split()
row[1]='999999999,0'
test_counts('fabricated node count','m 20 C ',f[:i]+[' '.join(row)]+f[i+1:])
raw=['r4520.100.raw','r4521.106.raw','r4521.107.raw','r4523.120.raw','r4523.121.raw','r4523.122.raw']
fixed=raw+['regular21.txt','rate23.cert','rate21.cert']
def rate(label,msg,file,body):
    bad(label,msg,[prices],[f for f in fixed if f!=file],{file:body})
rawfile='r4521.106.raw'
body=Path(rawfile).read_text().splitlines()
rate('census length','wrong published census count',rawfile,'\n'.join(body[1:]))
rate('census duplicate','isomorphic duplicate',rawfile,'\n'.join([body[0],body[0],*body[2:]]))
high=Path('rate23.cert').read_text().splitlines()
b=high.copy();b[0]=b[0].rsplit(' ',1)[0]+' 0'
rate('changed price target','assertion', 'rate23.cert','\n'.join(b))
b=high.copy();b[1]='G 0 '+b[1].split(' ',2)[-1]
rate('changed graph','wrong indexed graph','rate23.cert','\n'.join(b))
b=high.copy();b[3]='-1 '+b[3].split(' ',1)[1]
rate('negative weight','contains(&w)','rate23.cert','\n'.join(b))
low=Path('rate21.cert').read_text().splitlines()
b=low.copy();b[1]='W 1';b[2]='1'+' 0'*22
rate('unjustified low price','bad Gram inequality','rate21.cert','\n'.join(b))
rate('trailing vector','data.lines.next().is_none()','rate21.cert','\n'.join(low+['1 0']))
print('VERIFIED',n,'negative controls for the minimum-codegree reduction')
