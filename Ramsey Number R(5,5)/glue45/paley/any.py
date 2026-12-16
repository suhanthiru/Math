from one import *
import os
from concurrent.futures import ProcessPoolExecutor

def find_cores(n):
    orbits={}
    t=choices(n,1,3)
    bad=[sum((1<<i) for i in x) for x in t]
    for q in range(1<<n):
        if q.bit_count()>8 or any(q&s==s for s in bad):continue
        if n==17:
            best=min(sum(1<<((i*a*a+b)%17) for i in range(n) if q>>i&1) for a in range(1,9) for b in range(17))
        else:best=q
        orbits[best]=orbits.get(best,0)+1
    return orbits

def attempt(task):
    a,b,limit=task
    cs=cl(17,17,0,[(a,b)])
    st=time.time()
    with Solver(name="cadical195",bootstrap_with=cs) as s:
        s.conf_budget(limit)
        ok=s.solve_limited()
        return (a,b,16-a.bit_count()-b.bit_count(),ok,s.accum_stats()['conflicts'],round(time.time()-st,3),'' if not ok else ''.join('1' if i>0 else '0' for i in s.get_model()))
if __name__=='__main__':
    rep=find_cores(17);print(len(rep),flush=True)
    d={i:[k for k in rep if k.bit_count()==i] for i in range(9)}
    print([(i,len(d[i])) for i in range(9)],flush=True)
    tasks=[]
    for f in range(6,-1,-1):
        for q in range(8,(16-f+1)//2-1,-1):
            for k in range(3):
                a=d[q][k%len(d[q])];b=d[16-f-q][k%len(d[16-f-q])]
                if (a,b,100000) not in tasks:tasks.append((a,b,100000))
    with ProcessPoolExecutor(max_workers=4) as pool:
        for r in pool.map(attempt,tasks):print(*r,flush=True)
