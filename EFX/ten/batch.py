"""Lightweight disjoint parallel runs. Every job has a per-profile and total time budget."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import subprocess,sys,json,argparse
from pathlib import Path
def run(code):
    cmd=[sys.executable,"discover.py",code,"--out",args.out]+options
    r=subprocess.run(cmd,capture_output=True,text=True)
    (Path(args.out)/(code+'.log')).write_text(r.stdout+r.stderr)
    if r.returncode: print(code, 'failed',r.stderr[-500:],flush=True)
    else:print(r.stdout.strip().splitlines()[-1],flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=6)
    p.add_argument('--out',default='first')
    p.add_argument('--list')
    p.add_argument('--skip',default='')
    args,options=p.parse_known_args()
    Path(args.out).mkdir(exist_ok=True,parents=True)
    counts=json.loads(Path('census.json').read_text())
    work=Path(args.list).read_text().split() if args.list else sorted(counts,key=lambda k:-counts[k])
    work=[x for x in work if not any((Path(d)/(x+'.json')).exists() for d in ([args.out]+args.skip.split(',')))]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for job in as_completed(pool.submit(run,x) for x in work):job.result()
