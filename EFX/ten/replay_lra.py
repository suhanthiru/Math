"""Independent exact check of prefix menus. Constructs each comparison directly.
Run from the ten/ folder, e.g. python replay_lra.py --jobs 3 pairtest/*.json
"""
import sys,json,argparse,glob,hashlib,os,time
from concurrent.futures import ProcessPoolExecutor,as_completed
from pathlib import Path

def need(b,why):
    if not b:raise ValueError(why)
def read(path):
    raw=Path(path).read_bytes()
    d=json.loads(raw)
    need(set(d)=={'prefix','menu'},'unexpected keys')
    p=d['prefix']
    need(type(p)==list and len(p)==4,'four rows')
    for r in p:
        need(type(r)==list and 1<=len(r)<=10 and all(type(g)==int and g in range(10) for g in r) and len(set(r))==len(r),'bad prefix')
    menu=d['menu']
    need(type(menu)==list and menu and all(type(a)==str and len(a)==10 and set(a)<=set('0123') for a in menu),'bad owners')
    return p,menu,hashlib.sha256(raw).hexdigest()

def replay(task):
    path,timeout,simplex,prune=task
    t=time.perf_counter()
    import z3 as z
    p,menu,digest=read(path)
    N=range(4); G=range(10)
    x=[[z.Real(f'w_{i}_{g}') for g in G] for i in N]
    s=z.SolverFor('QF_LRA')
    if simplex: s.set('arith.solver',simplex)
    if timeout: s.set(timeout=timeout)
    # Each prefix element is maximal among all goods left at its turn.
    for i,r in enumerate(p):
        for g in G:
            s.add(x[i][g]>=0)
        for h,g in enumerate(r):
            for k in G:
                if k not in r[:h+1]:s.add(x[i][g]>=x[i][k])
    cache={}
    def value(i,a):
        if (i,a) not in cache:
            cache[i,a]=z.Sum([x[i][g] for g in a]) if a else z.RealVal(0)
        return cache[i,a]
    rank=[{g:(r.index(g) if g in r else 10) for g in G} for r in p]
    def covers(i,larger,smaller):
        # Greedy matching by rank. Equal unknowns cannot be paired with each other.
        if len(larger)<len(smaller):return False
        a=sorted(rank[i][g] for g in larger if g not in smaller)
        b=sorted(rank[i][g] for g in smaller if g not in larger)
        return all(u<=v and u<10 for u,v in zip(a,b))
    count=0
    for owners in menu:
        bundles=[tuple(g for g in G if owners[g]==str(i)) for i in N]
        fail=[]
        for i in N:
            trims=[tuple(h for h in b if h!=g) for j,b in enumerate(bundles) if j!=i for g in b]
            count+=len(trims)
            if prune:
                keep=[bundles[i]]
                for tr in trims:
                    if any(covers(i,h,tr) for h in keep): continue
                    keep=[keep[0]]+[h for h in keep[1:] if not covers(i,tr,h)]
                    keep.append(tr)
                trims=keep[1:]
            for u in trims:
                fail.append(value(i,u) >= value(i,bundles[i])+1)
        s.add(z.Or(fail))
    need(count==30*len(menu),'bad inequality count')
    r=s.check()
    return [str(path),','.join(''.join(map(str,row)) for row in p),str(r),len(menu),count,digest,round(time.perf_counter()-t,4),z.get_version_string(),simplex,prune]

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths',nargs='+')
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--ms',type=int,default=60000)
    parser.add_argument('--simplex',type=int,default=2)
    parser.add_argument('--prune',action='store_true')
    parser.add_argument('--log',type=Path)
    a=parser.parse_args()
    todo=[(f,a.ms,a.simplex,a.prune) for arg in a.paths for f in sorted(glob.glob(arg))]
    need(len(todo)>0,'empty file set')
    ok=True
    with ProcessPoolExecutor(max_workers=a.jobs) as pool:
        for future in as_completed(pool.submit(replay,x) for x in todo):
            item=future.result()
            if a.log:
                with a.log.open('a') as out:print(json.dumps(item),file=out)
            print(item[0],item[2],item[3],item[6],flush=True)
            if item[2]!='unsat':ok=False
    if not ok:raise SystemExit('some menus did not certify')
