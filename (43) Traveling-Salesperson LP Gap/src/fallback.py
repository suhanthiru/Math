"""Resolve probe records for the non-three-unit-cut bound by exact pricing."""
from collections import defaultdict,Counter
from fractions import Fraction as Q
import sys,re,json,gzip,time
from pathlib import Path
from opt import instance
from match_bonn import cores
from audit import check

def run(root,dest):
    targets=defaultdict(set)
    with open(root,encoding='utf-8-sig') as f:
        for l in f:
            m=re.search(r'probe n=(\d+) k=(\d+) idx=(\d+)',l)
            if m:
                n,k,t=map(int,m.groups())
                targets[n,k].add(t)
    t0=time.perf_counter()
    with open(dest,'w',encoding='ascii') as out:
        for (n,k),wanted in sorted(targets.items()):
            tally=Counter()
            for t,d,E in cores(n,k):
                if t not in wanted:continue
                r=instance(n,E,d,True);r['core_index']=t
                check(r)
                out.write(json.dumps(r,separators=(',',':'))+'\n')
                tally[Q(r['ratio'])]+=1
                wanted.remove(t)
                if not wanted:break
            if wanted:raise ValueError((n,k,wanted))
            print('RESOLVED',n,k,{str(q):tally[q] for q in sorted(tally)},'elapsed',round(time.perf_counter()-t0,2),flush=True)

if __name__=='__main__':run(*sys.argv[1:])
