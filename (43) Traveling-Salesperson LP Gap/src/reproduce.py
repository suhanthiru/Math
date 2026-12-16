"""Reproduce gap^+ on the smaller Bonn lists and the envelope series."""
from opt import *
import argparse,time,json,gzip

published={6:'10/9',7:'9/8',8:'8/7',9:'7/6',10:'20/17',11:'19/16',
           12:'6/5',13:'35/29',14:'17/14',15:'11/9',16:'27/22',17:'53/43',18:'26/21'}
counts={6:2,7:3,8:13,9:56,10:462,11:4973,12:68342}


def envelope(lengths):
    # Disjoint paths, two endpoint triangles
    n=0;E=[];U=[];V=[]
    for k in lengths:
        U.append(n);V.append(n+k)
        E.extend((v,v+1,2) for v in range(n,n+k))
        n+=k+1
    E.extend((a,b,1) for s in [U,V] for a,b in combinations(s,2))
    return n,sorted(E),2


def calc(job):
    n,i,E,d=job
    try:
        r=instance(n,E,d)
        r['id']=i
        return r
    except Exception as ex: raise RuntimeError((n,i,E,d)) from ex


def save(n,workers=1):
    t0=time.perf_counter()
    if workers>1:
        import multiprocessing as mp
        pool=mp.Pool(workers)
    jobs=((n,i,E,d) for i,(d,E) in enumerate(rows(n)))
    reader=pool.imap(calc,jobs,chunksize=12) if workers>1 else map(calc,jobs)
    best=alt=Q(0)
    wins=[];cnt=0
    with open(f'cert/bonn{n}.jsonl.gz','wb') as raw,gzip.GzipFile(filename='',mode='wb',mtime=0,fileobj=raw) as f:
        for r in reader:
            cnt+=1
            v=Q(r['ratio'])
            if v>best:best=v;wins=[]
            if v==best:wins.append(r['id'])
            if r['den']>2:alt=max(alt,v)
            f.write((json.dumps(r,separators=(',',':'))+'\n').encode('ascii'))
            if cnt%1000==0:print(n,cnt,best,round(time.perf_counter()-t0,2),flush=True)
    if workers>1:pool.close();pool.join()
    print('BONN',n,cnt,best,wins,'nonhalf',alt,'seconds',round(time.perf_counter()-t0,2),flush=True)
    if cnt!=counts[n] or str(best)!=published[n] or len(wins)!=1:raise ValueError('discrepancy')


def envelopes():
    with open('cert/envelopes.jsonl','w',encoding='ascii') as out:
        for n in range(6,22):
            k=(n-3)//3
            lengths=[k+(j<n%3) for j in range(3)]
            r=instance(*envelope(lengths))
            print('PATHS',n,lengths,r['ratio'],r['minimum'],r['steps'],flush=True)
            if n in published and r['ratio']!=published[n]:raise ValueError('unexpected ratio')
            r['lengths']=lengths
            out.write(json.dumps(r,separators=(',',':'))+'\n')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('-j',type=int,default=1)
    parser.add_argument('n',nargs='*',type=int)
    parser.add_argument('--paths',action='store_true')
    a=parser.parse_args()
    if a.paths:envelopes()
    for n in a.n:save(n,a.j)
