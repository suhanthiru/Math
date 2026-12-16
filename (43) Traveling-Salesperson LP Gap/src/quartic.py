"""Exact coverage test for the simple 4-regular prime pieces."""
from functools import lru_cache
from math import comb,factorial
import argparse,json,subprocess,os,gzip,shutil,hashlib
from pathlib import Path
from cover import labelled_degrees,require

@lru_cache(None)
def connected(n):
    all_graphs=labelled_degrees((4,)*n)
    return all_graphs-sum(comb(n-1,s-1)*connected(s)*labelled_degrees((4,)*(n-s))
                          for s in range(5,n))

def run(n,exe,new=False,archive=False):
    src=Path(f'.work/q{n}.g6')
    arc=Path(f'data/quartic/q{n}.g6.gz')
    if new:
        subprocess.run(['.work/genquarticg'+('.exe' if os.name=='nt' else ''),'-cg',str(n),src],check=True)
    elif not src.exists():
        with gzip.open(arc,'rb') as f,src.open('wb') as g:shutil.copyfileobj(f,g)
    if archive:
        arc.parent.mkdir(parents=True,exist_ok=True)
        with arc.open('wb') as f,gzip.GzipFile(fileobj=f,filename='',mode='wb',mtime=0) as o,src.open('rb') as g:
            shutil.copyfileobj(g,o)
    dest=Path(f'.work/prime{n}.g6')
    raw=subprocess.check_output([exe,str(n),str(n),'-quartic',src,dest],text=True)
    h,*rest=raw.splitlines()
    u=h.split()
    info={k:int(v) for k,v in zip(u[:-2:2],u[1:-2:2])}
    freq={}
    for s in rest:
        a,b,c=s.split()
        aut,count=int(b),int(c)
        require(a=='aut' and aut not in freq and aut>0 and count>0 and factorial(n)%aut==0)
        freq[aut]=count
    total=connected(n)
    with dest.open('rb') as f:
        require(sum(1 for line in f)==info['prime'])
    require(n==info['n'] and sum(freq.values())==info['connected'])
    require(sum(count*(factorial(n)//a) for a,count in freq.items())==total)
    info.update(labelled=total,orders=freq,sha256=hashlib.sha256(dest.read_bytes()).hexdigest())
    Path(f'cert/quartic{n}.json').write_text(json.dumps(info,sort_keys=True)+'\n')
    print('QUARTIC',h,'labelled connected',total,'OK',flush=True)

if __name__=='__main__':
    t=argparse.ArgumentParser()
    t.add_argument('n',nargs='+',type=int)
    t.add_argument('--generator',action='store_true')
    t.add_argument('--archive',action='store_true')
    t.add_argument('--exe',default='.work/cover'+('.exe' if os.name=='nt' else ''))
    a=t.parse_args()
    for n in a.n:run(n,a.exe,a.generator,a.archive)
