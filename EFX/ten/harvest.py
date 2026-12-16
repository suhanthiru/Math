"""Produce solver-free proof files from successful searches, one case at a time."""
from pathlib import Path
from emit import emit
from verify import cases,check_file
import argparse,traceback,json,time,gc,sys
DEFAULTS=['circP','circF','probeP','tuneF/4099_g42_4_20_0','probeC']
def tasks(directories):
    for folder in directories:
        for path in Path(folder).glob('T*s*.json'):
            if path.stem in cases:yield path

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=Path('proofs'))
    p.add_argument('--solver',default='g42')
    p.add_argument('--limit',type=int,default=240000)
    p.add_argument('--n',type=int,default=150)
    p.add_argument('--only',default='')
    p.add_argument('dirs',nargs='*')
    a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True)
    done={f.name.split('.')[0] for f in a.out.glob('T*.json.gz')}
    group=set(a.only.split(';')) if a.only else cases
    tried=set()
    for _ in range(a.n):
        deck=[f for f in tasks(a.dirs or DEFAULTS) if f.stem in group-done and f not in tried]
        if not deck:break
        f=min(deck,key=lambda f:f.stat().st_size)
        tried.add(f)
        try:
            d=emit(f,a.out,a.solver,a.limit,True)
            if d['case']!=f.stem:raise ValueError('wrong label')
            done.add(d['case'])
            del d
        except Exception as x:print('ERROR',f,repr(x)[:450],flush=True)
        gc.collect()
    print('produced',len(done&cases),'of',len(cases),'remaining',len(cases-done))
if __name__=='__main__':main()
