"""Replay previously unseen certificates, preferring small one-shot proofs."""
from pathlib import Path
import argparse,json
from check_sat import proof,read
from track import checked,shape,pairs,get_census,report

def main():
    p=argparse.ArgumentParser()
    p.add_argument('folders',nargs='+')
    p.add_argument('--logs',default='satchecks.jsonl')
    p.add_argument('--skip',default='')
    p.add_argument('--solver',default='m22')
    p.add_argument('--limit',type=int,default=600000)
    p.add_argument('--steps',type=int,default=1000)
    p.add_argument('--full',action='store_true')
    p.add_argument('--out')
    a=p.parse_args()
    logs=a.logs.split(';'); log=Path(a.out or logs[-1])
    if str(log) not in logs:logs.append(str(log))
    done=checked(logs);census=get_census()
    seen=set(a.skip.split(';'))
    for _ in range(a.steps):
        jobs=[]
        for folder in a.folders:
            for file in Path(folder).glob('*.json'):
                if file.stem in seen or file.stem not in census or shape(pairs(file.stem)) in done:continue
                jobs.append(file)
        if not jobs:break
        f=min(jobs,key=lambda f:(-census[f.stem],f.stat().st_size))
        seen.add(f.stem)
        prefix=read(f)[0]['prefix']
        if prefix!=[list(t) for t in pairs(f.stem)]:raise ValueError(f)
        z=proof(f,a.solver,a.full,a.limit)
        with log.open('a') as out:print(json.dumps(z),file=out)
        print(z['path'],z['answer'],z['conflicts'],z['total'],flush=True)
        if z['answer']=='unsat':done[shape(prefix)]=z
    report(census,done)
if __name__=='__main__':main()
