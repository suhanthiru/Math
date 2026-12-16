"""Test simultaneous dephasing of Alice about two complementary axes."""
from flow import trial
import json
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(4) as pool,open("results/spin.jsonl","w") as f:
        for n,w,N in [(3,'alice',32),(3,'both',12),(2,'alice',8),(4,'alice',12)]:
            r=list(pool.map(trial,[(38945+i,n,w,650) for i in range(N)]))
            for y in r:print(json.dumps(y),file=f)
            best=min(r,key=lambda y:y["score"])
            print({k:y for k,y in best.items() if k!='rho'},flush=True)
