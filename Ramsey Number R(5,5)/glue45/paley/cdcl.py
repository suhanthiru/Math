"""Crossing formula on two copies of P17, augmented by any small red graph."""
from twored import G,M,BASE,crosses,Solver
from itertools import combinations
from collections import Counter
from functools import lru_cache
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import time,sys,os,tempfile
tempfile.tempdir=str(Path.cwd())

def extra(a,b,n,w):
    for c in (0,1): # 1 for blue
        for k in (1,2,3):
            for s in combinations(range(n),k):
                if any(((w>>(j*(j-1)//2+i))&1)==c for i,j in combinations(s,2)):continue
                x=y=M
                for i in s:
                    x&=a[i] if c else M^a[i]
                    y&=b[i] if c else M^b[i]
                yield from crosses(c,5-k,x,y)

def task(data):
    i,j,a,b,n,w,solver,budget,proof=data
    st=time.perf_counter()
    f=list(extra(a,b,n,w))+BASE
    with Solver(name=solver,bootstrap_with=f,with_proof=bool(proof)) as s:
        s.conf_budget(budget)
        result=s.solve_limited()
        size=0
        if result==False and proof:
            p=s.get_proof()
            adds=[line for line in p if not line.startswith('d')]
            size=sum(map(len,adds))
            if proof==2:
                Path(f'clause_{i}_{j}.rup').write_text('\n'.join(adds)+'\n',encoding='ascii')
        if result:
            code=''.join('1' if x>0 else '0' for x in s.get_model()[:289])
            assert all(any((code[abs(v)-1]=='1')==(v>0) for v in clause) for clause in f)
            Path(f'witness_{i}_{j}.txt').write_text(code+'\n')
        return i,j,solver,len(f),result,s.accum_stats()['conflicts'],size,round(time.perf_counter()-st,3)
if __name__=='__main__':
    n,w,cpus,budget,proof,limit=map(int,sys.argv[1:7])
    fn=sys.argv[7];trials=sys.argv[8:]
    lines=[tuple(map(int,line.split())) for line in open(fn+'.masks')]
    cases=[tuple(map(int,line.split())) for line in open(fn+'.todo')]
    if limit:cases=cases[:limit]
    total=Counter()
    jobs=[(i,j,lines[i],lines[j],n,w,s,budget,proof) for i,j in cases for s in trials]
    with ProcessPoolExecutor(max_workers=cpus) as pool:
        for r in pool.map(task,jobs):
            print(*r,flush=True)
            total[r[2],r[4]]+=1
    print(total)
