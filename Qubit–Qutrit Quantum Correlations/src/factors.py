"""Rerun individual multistarts, retaining the factors *before* forming rho."""
import argparse,json
from pathlib import Path
import numpy as np
from cqc import load_matrix
from search import run_one

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',default='tmp/rerun-factors.json')
    args=p.parse_args()
    rows={r["seed"]:r for line in open("results/gram.jsonl") for r in [json.loads(line)]}
    out={}
    for name in ["balanced","biased","strong","roundoff"]:
        seed=json.loads(Path("inputs/"+name+".json").read_text())['source_seed']
        row=rows[seed]
        v=run_one((3,row['rank_cap'],seed,row['method'],700),save_factor=True)
        diff=float(np.max(abs(load_matrix(row["rho"])-load_matrix(v["rho"]))))
        print(name,seed,'max deviation of binary64 density',diff,'gaps',row["gap"],v["gap"])
        out[name]=dict(seed=seed,rank_cap=row['rank_cap'],mode=row['method'],
                       deviation=diff,binary64_gap=v["gap"],factor=v["factor"])
    Path(args.out).write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
