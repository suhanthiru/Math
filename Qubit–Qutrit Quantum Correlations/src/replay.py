"""Replay all saved 2x3 optimizations and certify the decimal Gram states.
Use --verify to skip the optimizer and read the archived factors instead.
"""
import argparse,json
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from interval_gram import ctx,evaluate
from cqc import load_matrix
from search import run_one

def check(row):
    spec=json.loads(json.dumps(row["factor"]),parse_float=str)
    for bits in (192,320,512,768):
        ctx.prec=bits
        try:
            g=evaluate(spec)
            if g[-1]>0:
                return {'seed':row['seed'],'bits':bits,'values':[v.str(25) for v in g]}
        except (ArithmeticError,ValueError,RuntimeError):
            pass
    raise ArithmeticError("inspect factor for seed "+str(row["seed"]))

def replay(old):
    seed=old['seed']
    r=run_one((3,old['rank_cap'],seed,old['method'],700),save_factor=True)
    diff=float(np.max(abs(load_matrix(r['rho'])-load_matrix(old['rho']))))
    y=dict(seed=seed,deviation=diff,factor=r['factor'])
    return y

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--verify',action='store_true')
    p.add_argument('--resume',action='store_true')
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--factors',default='inputs/all-factors.jsonl')
    p.add_argument('--result',default='tmp/confirmed.jsonl')
    args=p.parse_args()
    Path(args.result).parent.mkdir(parents=True,exist_ok=True)
    if not args.verify:
        Path(args.factors).parent.mkdir(parents=True,exist_ok=True)
    original=[json.loads(x) for x in Path("results/gram.jsonl").read_text().splitlines()]
    if not args.verify:
        start=0
        if args.resume and Path(args.factors).exists():
            seeds=[json.loads(line)['seed'] for line in Path(args.factors).read_text().splitlines()]
            start=len(seeds)
            if seeds!=[x['seed'] for x in original[:start]]:
                raise ValueError('different search prefix')
        with ProcessPoolExecutor(args.workers) as pool,open(args.factors,'a' if start else 'w') as f:
            for i,u in enumerate(pool.map(replay,original[start:]),start):
                print(json.dumps(u,separators=(',',':')),file=f,flush=True)
                if (i+1)%100==0:print(i+1,'runs replayed',flush=True)
    # Load decimal strings without a floating point round-trip in verification mode.
    factors=[json.loads(line,parse_float=str) for line in Path(args.factors).read_text().splitlines()]
    if len(factors)!=960 or [x['seed'] for x in original]!=[x['seed'] for x in factors]:
        raise ValueError("incomplete or misordered state list")
    print('largest difference from saved density',max(float(w['deviation']) for w in factors))
    print('negative floating gaps',sum(x['gap']<0 for x in original))
    with open(args.result,'w') as f:
        for i,y in enumerate(factors):
            ans=check(y)
            print(json.dumps(ans),file=f,flush=True)
    print('VERIFIED 960 positive interval gaps')
if __name__=='__main__':main()
