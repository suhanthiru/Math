from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
from subprocess import run
import sys,itertools,argparse
def work(pair):
    code,value=pair
    mode,solver,batch,policy,step=value.split('/')
    out=Path(a.out)/('_'.join([mode,solver,batch,policy,step]))
    out.mkdir(exist_ok=True,parents=True)
    path=out/(code+'.log')
    if path.exists():return
    cmd=[sys.executable,'hybrid.py',code,'--solver',solver,'--out',str(out),'--mode',mode,'--batch',batch,'--policy',policy,'--init',step,*options]
    r=run(cmd,capture_output=True,text=True)
    path.write_text(r.stdout+r.stderr)
    if r.returncode:print(value,code,'failed',r.returncode,r.stderr[-300:],flush=True)
    else: print(value,r.stdout.strip().splitlines()[-1],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',default='tune')
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--codes')
    p.add_argument('--params')
    a,options=p.parse_known_args()
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        for f in as_completed(pool.submit(work,pair) for pair in itertools.product(a.codes.split(';'),a.params.split(';'))):f.result()
