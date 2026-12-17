"""Replay the entire deficit classification with two independent executables.
Run in ten/. No persistent output files are written by this wrapper.
"""
from pathlib import Path
from re import fullmatch
from subprocess import run
import sys

def need(x,msg):
    if not x:raise ValueError(msg)

def inspect(log,mode):
    rows=log.splitlines()
    tag='signed path' if mode==0 else 'heavy-first'
    target=(13357652,7805304)[mode]
    need(rows and rows.pop()==f'VERIFIED {target} {tag} completions','invalid total or incomplete run')
    wanted={(w,s) for s in range(25,33) for w in range(13,18) if 2*w>s}
    total=0
    for row in rows:
        line=(r'W (\d+) s (\d+) path lists (\d+) completions (\d+) rejections \[(\d+), (\d+), (\d+), (\d+)\]',
              r'W (\d+) s (\d+) cores (\d+) completions (\d+) rank (\d+) subspace (\d+) det (\d+)')[mode]
        m=fullmatch(line,row)
        need(m,'malformed summary')
        w,s,t,n,*b=map(int,m.groups())
        need((w,s) in wanted,'omitted/duplicate order')
        wanted.remove((w,s))
        need(sum(b)==n and (n==0 or t>0),'unexplained completion')
        total+=n
    need(not wanted and total==target,'incomplete coverage')
    return total

def challenge(log,mode):
    lines=log.splitlines()
    bad=[lines[1:],lines+lines[-1:],lines[:-1],[lines[0]]+lines,
         [lines[0].replace('completions 0','completions 1')]+lines[1:]]
    for broken in bad:
        try:inspect('\n'.join(broken),mode)
        except ValueError:continue
        raise ValueError('bad record passed')
    return len(bad)

def main():
    root=Path(__file__).resolve().parent
    need(1<=len(sys.argv)<=3,'pass zero or two program names')
    need(len(sys.argv)!=2,'need both independent programs')
    for k,name in enumerate(('support-rows.log','heavy.log')):
        log=(root/name).read_text(encoding='ascii')
        n=inspect(log,k)
        checks=challenge(log,k)
        print('summary',name,n,'completions,',checks,'damaged summaries rejected',flush=True)
        if len(sys.argv)==3:
            output=run([str(Path(sys.argv[k+1]).resolve(strict=True))],text=True,
                       capture_output=True,check=True).stdout
            need(inspect(output,k)==n and output.splitlines()==log.splitlines(),'replay differs')
            print('fresh computation matched',name,flush=True)
    if len(sys.argv)==3:print('VERIFIED both full enumerations')
    else:print('Inventory check only. Supply both executables to recompute.')
if __name__=='__main__':main()
