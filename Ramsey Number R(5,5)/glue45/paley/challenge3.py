"""Negative controls beyond the twelve controls of the one-block classification."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from contextlib import redirect_stdout
from io import StringIO
from sys import argv
import os
from plan3 import plan,six,seven

def check(reason,*args):
    try:
        with redirect_stdout(StringIO()):plan(*args)
    except ValueError as e:
        if reason not in str(e):raise
    else:raise ArithmeticError(reason)
    print('rejected',reason,flush=True)

src=Path('all.cert').read_text()
check('equal-side coverage',src,{w:k for w,k in six.items() if w!=3441})
check('mixed coverage',src,six,seven-{39598})
check('repeated file label',src,six|{1141:25})
check('diamond classes',src.replace('Y 6 119 ','Y 6 0 '))
check('size of class list',src.replace('Y 7 104099','N 7 104099'))
check('invalid equal-side word',src,six|{1469:49})
gen,mix=(str(Path(x).resolve(strict=True)) for x in argv[1:])
def trial(label,expected,cmd,files):
    with TemporaryDirectory(dir=Path.cwd()) as tmp:
        for k,t in files.items():(Path(tmp)/k).write_text(t,encoding='ascii')
        res=run(cmd,cwd=tmp,env=dict(os.environ,THREADS='1'),text=True,capture_output=True)
        if not res.returncode or expected not in res.stderr:
            raise ArithmeticError((label,res.returncode,res.stdout[-500:],res.stderr[-500:]))
        print(label,'rejected',expected,flush=True)

f={'a.trees':''}
trial('empty six-vertex local file','uncovered alignment',[gen,'a.trees','3875'],f)
s=Path('extra46.all').read_text().splitlines()
trial('repeated whole alignment','duplicate whole proof',[gen,'a.trees','1465=a.all'],f|{'a.all':s[0]+'\n'+s[0]})
trial('missing child on six-vertex case','missing child',[gen,'a.trees','1465=a.all'],f|{'a.all':s[0][:-3]})
s=Path('dual104052.all').read_text().strip()
g=f|{'r44_16.g6':Path('r44_16.g6').read_text()}
trial('missing child in mixed case','missing child',[mix,'104052','a.trees','a.all'],g|{'a.all':s[:-3]})
trial('unsupported leaf in mixed case','leaf without contradiction',[mix,'104052','a.trees','a.all'],g|{'a.all':s.rsplit(' ',1)[0]+' fff'})
print('VERIFIED 11 additional negative controls')
