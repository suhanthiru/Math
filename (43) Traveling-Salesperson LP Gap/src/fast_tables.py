"""Generate compact rooted tables. Replay uses only the standard library.
Each input graph is taken in the ordered stream extracted by quartic.py.
The C routines are used only during discovery, never during the proof check.
"""
import argparse,gzip,json,os,subprocess,sys,time,hashlib
from collections import Counter
from pathlib import Path
from center_aux import decode
from check_local import must,verify

def paths(n):
    path=Path(f'.work/prime{n}.g6')
    info=json.loads(Path(f'cert/quartic{n}.json').read_text())
    must(hashlib.sha256(path.read_bytes()).hexdigest()==info['sha256'],'wrong graph stream')
    return path,info['prime']

def index(n,i,parts):
    return Path(f'.work/rooted{n}_{i:02d}of{parts:02d}.raw')
def dest(n,i,parts):
    return Path(f'cert/roots/q{n}_{i:02d}of{parts:02d}.jsonl.gz')

def generate(task):
    n,i,parts,a,b=task
    path,total=paths(n)
    target=index(n,i,parts)
    out=subprocess.run(['.work/root_fast'+('.exe' if os.name=='nt' else ''),str(n),path,target,str(a),str(b)],
                       check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    print('PROPOSAL',i, out.stdout.decode().strip(),flush=True)

def patch_table(E,p,F,parities,stats):
    from local_gen import make_system,allowed,find_sol
    n=len(E)//2
    missing=[h for h in range(-1,3) if not F[h+1]]
    pats=[7]*n;pats[p]=1
    covers={h:[] for h in missing}
    stats['fallback']+=len(missing)
    modes=[(1,2,1),(1,2,0),(2,2,2),(2,3,5),(3,3,6),(4,5,8)]
    for k,cap,f in modes:
        pack=make_system(E,p,parities,k,cap,f)
        if pack is None:continue
        for h in missing.copy():
            while True:
                request=allowed(pats,covers[h])
                if not request:
                    missing.remove(h)
                    break
                ans=find_sol(pack,p,h,request)
                if not ans:break
                box,terms=ans
                must(box not in covers[h])
                covers[h].append(box);F[h+1].append(terms)
        if not missing:break
    if missing:raise ValueError((p,missing))

def tables(task):
    n,i,parts,a,b=task
    path,total=paths(n)
    arc=dest(n,i,parts)
    arc.parent.mkdir(exist_ok=True)
    stats=Counter()
    start=time.perf_counter()
    def records():
        with index(n,i,parts).open() as source, path.open('rb') as graphs:
            for j in range(b):
                s=graphs.readline()
                if j<a:continue
                raw=source.readline()
                k,parents=json.loads(raw)
                must(k==j and len(parents)==n and all(len(z)==4 for z in parents))
                E=decode(s,n)
                pars=None
                for p,F in enumerate(parents):
                    families=[[L] if L else [] for L in F]
                    if not all(F):
                        if pars is None:
                            from local_gen import parity_sets
                            pars=list(parity_sets(E,4))
                        try:patch_table(E,p,families,pars,stats)
                        except Exception as err:raise RuntimeError((j,p)) from err
                    parents[p]=[p,families]
                if stats['fallback'] and (j-a+1)%1000==0:
                    print('TABLES',i,j+1,dict(stats),round(time.perf_counter()-start),flush=True)
                yield [j,[],parents]
            must(not source.readline())
    with arc.open('wb') as f,gzip.GzipFile(filename='',mode='wb',mtime=0,fileobj=f,compresslevel=4) as out:
        for rec in records():out.write((json.dumps(rec,separators=(',',':'))+'\n').encode('ascii'))
    print('TABLES_DONE',i,dict(stats),round(time.perf_counter()-start),flush=True)

def check(task):
    n,i,parts,a,b=task
    path,total=paths(n)
    stats=Counter();peak=0
    start=time.perf_counter()
    with gzip.open(dest(n,i,parts),'rb') as src,path.open('rb') as graphs:
        for j in range(b):
            s=graphs.readline()
            if j<a:continue
            must(s)
            E=decode(s,n)
            k,T,F=json.loads(src.readline())
            must(type(k) is int and k==j and not T)
            try:counts,weight=verify(n,E,(T,F),False,False)
            except Exception as e:raise RuntimeError(f'order {n} graph {k}') from e
            stats.update(counts);peak=max(weight,peak)
        must(not src.read(1))
        if b==total:must(not graphs.read(1))
    must(stats['graphs']==b-a and stats['records']==n*(b-a))
    print('CHECKED',i,a,b,dict(stats),'peak',peak,'sec',round(time.perf_counter()-start),flush=True)
    return stats,peak

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int)
    p.add_argument('--parts',type=int,default=8)
    p.add_argument('--indices',nargs='+',type=int)
    p.add_argument('-j',type=int,default=1)
    p.add_argument('--generate',action='store_true')
    p.add_argument('--tables',action='store_true')
    p.add_argument('--nocheck',action='store_true')
    a=p.parse_args()
    path,total=paths(a.n)
    ids=a.indices if a.indices else list(range(a.parts))
    must(a.parts>0 and all(0<=i<a.parts for i in ids))
    tasks=[(a.n,i,a.parts,i*total//a.parts,(i+1)*total//a.parts) for i in ids]
    if a.j>1:
        from multiprocessing import get_context
        pool=get_context('spawn').Pool(a.j)
        run=pool.map
    else:run=lambda f,it:list(map(f,it))
    if a.generate:run(generate,tasks)
    if a.tables:run(tables,tasks)
    if not a.nocheck:
        res=run(check,tasks)
        if sorted(ids)==list(range(a.parts)):
            sums=sum((r[0] for r in res),Counter())
            must(sums['graphs']==total)
            print('ROOT_ALL_OK',a.n,dict(sums),'peak',max(r[1] for r in res),flush=True)
    if a.j>1:pool.close();pool.join()

if __name__=='__main__':main()
