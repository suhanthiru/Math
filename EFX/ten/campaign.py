"""Concurrent worker driver, one search per subregion."""
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
from subprocess import run
import json,sys,time,argparse
from split import refine,children
def work(item):
    code,backend=item
    folder=Path(args.out) / backend if len(backends)>1 else Path(args.out)
    path=folder/(code+'.log')
    folder.mkdir(exist_ok=True,parents=True)
    if any((d/(code+'.json')).is_file() for d in [folder]+list(map(Path,args.skip.split(';')))):return
    r=run([sys.executable,'hybrid.py',code,'--solver',backend,'--out',str(folder),*options],
        capture_output=True,text=True)
    path.write_text(r.stdout+r.stderr)
    if r.returncode:print(backend,code,'failed',r.returncode,r.stderr[-300:],flush=True)
    else: print(backend,r.stdout.strip().splitlines()[-1],flush=True)

if __name__=='__main__':
    ps=argparse.ArgumentParser()
    ps.add_argument('--out',default='hseries')
    ps.add_argument('--jobs',type=int,default=4)
    ps.add_argument('--solvers',default='cd19')
    ps.add_argument('--list')
    ps.add_argument('--skip',default='')
    ps.add_argument('--codes')
    args,options=ps.parse_known_args()
    counts=json.loads(Path("census.json").read_text())
    codes=(Path(args.list).read_text().split() if args.list else args.codes.split(';') if args.codes else sorted(counts,key=lambda k:-counts[k]))
    backends=args.solvers.split(',')
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for f in as_completed(pool.submit(work,(code,b)) for code in codes for b in backends):f.result()
