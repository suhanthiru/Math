"""Compare the two generated sparse lists as sets on every support."""
from sparse_run import command
import subprocess,sys
from pathlib import Path
import json,re

def main(n):
    stem=f'9_{n}'
    a=Path('data/augmented')
    files=[a/(stem+'.g6'),a/(stem+'.txt'),
           Path('data/supports')/(stem+'.g6'),Path('data/cores')/(stem+'.txt')]
    s=subprocess.check_output(command('compare',n,9,*files),text=True)
    print(s,end='',flush=True)
    h=json.loads(Path('cert/sparse',stem+'.json').read_text())
    result=s.strip().splitlines()[-1]
    values=dict((k,int(x)) for k,x in re.findall(r'(\w+)=(\d+)',result))
    if (not result.startswith('EXACT_MATCH ') or
        values!=dict(n=n,k=9,supports=h['blocks'],full=h['full'],orbits=h['orbits'])):
        raise ValueError(('unexpected comparison',n,h,result))

if __name__=='__main__':
    for n in list(map(int,sys.argv[1:])) or [17,18]:main(n)
