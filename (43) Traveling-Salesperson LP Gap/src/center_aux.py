"""Check the 6-tree certificates and handle every exception by a parity table."""
import os,sys,json,hashlib,argparse,gzip,shutil,time,subprocess
from pathlib import Path
from collections import Counter
from check_local import verify,must

def decode(line,n):
    z=line.strip()
    must(z[0]-63==n and len(z)==1+(n*(n-1)//2+5)//6)
    g=iter((w-63)>>b&1 for w in z[1:] for b in range(5,-1,-1))
    return [(i,j) for j in range(1,n) for i in range(j) if next(g)]

def read(path,n):
    with path.open('rb') as src:
        for s in src:
            i,t=s.strip().split()
            yield int(i),decode(t,n),True

def generate(path,n,extra,jobs):
    from local_gen import one
    t=time.perf_counter()
    if jobs>1:
        import multiprocessing as mp
        pool=mp.Pool(jobs)
        reader=pool.imap(one,read(extra,n),chunksize=1)
    else:reader=map(one,read(extra,n))
    S=Counter();cnt=0
    with path.open('wb') as f,gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0) as dest:
        for line,stats,sec in reader:
            if not line:raise RuntimeError((stats,sec))
            dest.write((line+'\n').encode('ascii'))
            cnt+=1;S.update(stats)
            if cnt%200==0:print(n,'extra',cnt,dict(S),round(time.perf_counter()-t,2),flush=True)
    if jobs>1:pool.close();pool.join()
    print('EXTRA_GENERATED',n,cnt,dict(S),round(time.perf_counter()-t,2),flush=True)

def run(n,arc,make,jobs):
    info=json.loads(Path(f'cert/quartic{n}.json').read_text())
    G=Path(f'.work/prime{n}.g6')
    stream=Path(f'cert/center{n}.txt.gz')
    extra=Path(f'.work/extra{n}.g6')
    table=Path(f'cert/center{n}_extra.jsonl.gz')
    exe='.work/check_center'+('.exe' if os.name=='nt' else '')
    must(hashlib.sha256(G.read_bytes()).hexdigest()==info['sha256'])
    if arc:
        with stream.open('wb') as f,gzip.GzipFile(fileobj=f,filename='',mode='wb',mtime=0,compresslevel=5) as o:
            with open(f'.work/center{n}.txt','rb') as src:shutil.copyfileobj(src,o,2**20)
    with gzip.open(stream,'rb') as src,subprocess.Popen([exe,str(n),G,'-',extra],stdin=subprocess.PIPE) as p:
        try:
            with p.stdin as out:shutil.copyfileobj(src,out,2**20)
        except BrokenPipeError:pass
        must(p.wait()==0,'external factor verifier')
    if make:generate(table,n,extra,jobs)
    t=time.perf_counter()
    S=Counter()
    with gzip.open(table,'rt') as f:
        for i,E,_ in read(extra,n):
            k,perms,rows=json.loads(next(f));must(k==i)
            z,W=verify(n,E,(perms,rows),True,check_graph=False)
            S.update(z)
        must(not f.read(1))
    print('EXTRA_CHECK',n,dict(S),'total',info['prime'],'OK',round(time.perf_counter()-t,3),flush=True)

if __name__=='__main__':
    t=argparse.ArgumentParser()
    t.add_argument('n',nargs='+',type=int)
    t.add_argument('--archive',action='store_true')
    t.add_argument('--make',action='store_true')
    t.add_argument('-j',type=int,default=1)
    a=t.parse_args()
    for n in a.n:run(n,a.archive,a.make,a.j)
