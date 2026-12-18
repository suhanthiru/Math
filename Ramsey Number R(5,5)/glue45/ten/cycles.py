"""Independent restart of both single-graph and quotient searches."""
from pathlib import Path
from subprocess import run
from sys import argv
import sys

def need(ok,why):
    if not ok:raise ValueError(why)

def inspect(rows,which):
    body=rows.splitlines()
    need(body,'empty transcript')
    if which==0:
        need(body[-1]=='VERIFIED 128 systems','missing last row')
        found=set()
        for row in body[:-1]:
            p,b,n,c,s=map(int,row.split())
            need((p,b) not in found and s==0 and 1<=n<=c,'bad label or unresolved system')
            found.add((p,b))
        need(found=={(p,b) for p in range(2) for b in range(64)},'incomplete switch cover')
    elif which==1:
        need(len(body)==6 and body[-1]=='VERIFIED two normalized ten-row systems','normalization')
        for i,k in enumerate((6,8,10)):
            need(body[i]==f'Checked degree-five part {k}, labelled survivors {120 if i==2 else 0}','lift count')
        for i,j in enumerate((8728190,8914470)):
            need(f' pairs {j} visits ' in body[3+i],'pair count')
    else:
        need(body[-1]=='VERIFIED graph of singles' and len(body)==4,'single inventory')
        for i,s in enumerate((0,0,120)):
            need(body[i]==f'single degree-five part {6+2*i} sign-labelled {s}','single graph count')

def main():
    need(len(argv)==3,'pass the C++ and Rust program names')
    here=Path(__file__).resolve().parent
    for i,(ref,cmd) in enumerate(zip(('halves','circles','singles'),
        ([str(Path(argv[1]).resolve(strict=True))],[str(Path(argv[2]).resolve(strict=True))],[sys.executable,'-B','singles.py']))):
        saved=(here/(ref+'.log')).read_text(encoding='ascii')
        inspect(saved,i)
        for broken in (saved.splitlines()[1:],saved.splitlines()[:-1],saved.splitlines()+saved.splitlines()[-1:]):
            try:inspect('\n'.join(broken),i)
            except ValueError:continue
            raise ArithmeticError('damaged results accepted')
        fresh=run(cmd,cwd=here,capture_output=True,check=True,text=True).stdout
        inspect(fresh,i)
        need(saved.splitlines()==fresh.splitlines(),'transcript changed')
        print('VERIFIED fresh',ref,'and three damaged-transcript controls',flush=True)
    print('VERIFIED cycle reduction, both graph inventories and both quotient searches')
if __name__=='__main__':main()
