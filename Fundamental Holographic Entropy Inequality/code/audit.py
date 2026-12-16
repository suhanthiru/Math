"""Replay the pinned integer catalogue seeds in parallel. Requires the sparse
HEC checkout, zstandard, and the small audit.cpp bridge with the pinned decoder.
Outputs have no timing or solver data. Each input row and every induced edge
is checked afresh. No facet-status assumption enters.
"""
from catalogue import *
from concurrent.futures import ThreadPoolExecutor
from collections import deque
import ctypes as c,sys,os,time,gzip,base64
from verify import require

def init():
    lib=c.CDLL(str(Path('tmp/audit.dll' if os.name=='nt' else 'tmp/audit.so').resolve()))
    return lib.verify_seed

def encode(s):
    kind=s['kind']
    if kind=='integer-interval-closure':
        require(s['policy'] in ('lower','upper') and type(s['pairs'])==bool,'closure policy')
        a=[s['anchors'],s['enumeration'],int(s['pairs']),int(s['policy']=='upper'),s['choice_count'],len(s['exceptions'])]
        for i,v in s['exceptions']:a.extend([i,int(v)])
        return 0,a,b''
    if kind=='integer-cut-dnf':
        a=[len(s['terms'])]
        for i,j in s['terms']:a.extend([int(i),int(j)])
        for g in s['groups']:
            for layer in g:a.append(len(layer));a.extend(layer)
        return 1,a,b''
    if kind=='compatible-scalar-dag':
        require(int(s['scale'])==1,'non-integer DAG')
        a=[len(s['terminals']),len(s['nodes']),*map(int,s['terminals'])]
        for z in s['nodes']:a.extend(z)
        a.extend(s['roots'])
        return 2,a,b''
    if kind=='compatible-count-table':
        require(s['rows']['encoding']=='bounded-integers','non-integer table')
        return 3,[],base64.b64decode(s['rows']['data'],validate=True)
    raise ValueError('unexpected proof type')

def run_one(fn,r,s):
    z,aux,blob=encode(s)
    require(all(type(v)==int and -(1<<31)<=v<1<<31 for v in aux),'32 bit program values')
    buf=(c.c_int*len(aux))(*aux)
    v=(c.c_int*63)(*r['vector'])
    stats=(c.c_uint64*3)()
    err=c.create_string_buffer(256)
    rc=fn(v,z,buf,len(aux),blob,len(blob),stats,err)
    require(rc==0,f"row {r['row']} {r['kind']} {err.value!r}")
    if z==3:require(s['rows']['count']==stats[0],'row count')
    return [r['row'],z,*list(stats)]
def run(workers=5,stop=0,resume=1):
    clock=time.monotonic;start=clock()
    fn=init()
    tmp=Path('tmp/audit6.progress')
    rows={}
    if resume and tmp.exists():
        for s in tmp.read_text().splitlines():
            x=json.loads(s)
            if x[0]==COMMIT:rows[x[1][0]]=x[1]
    print('replay',len(rows),'prior rows',flush=True)
    jobs=deque()
    points=edges=0
    with tmp.open('a') as progress,ThreadPoolExecutor(max_workers=workers) as pool:
        def collect():
            nonlocal points,edges
            row=jobs.popleft().result()
            rows[row[0]]=row
            points+=row[2];edges+=row[3]
            print(json.dumps([COMMIT,row],separators=(',',':')),file=progress)
            n=len(rows)
            if n<=5 or n in (25,50,100,200,500) or n%1000==0:
                progress.flush()
                print(n,'validated',points,edges,'s',round(clock()-start,1),flush=True)
        fractional=[]
        for r,s in inventory(6,with_program=True):
            if r['seed_scale']!=1:
                fractional.append(r['row'])
                continue
            if r['row'] in rows:continue
            if stop and len(rows)+len(jobs)>=stop:break
            jobs.append(pool.submit(run_one,fn,r,s))
            if len(jobs)>=workers*6:collect()
        while jobs:collect()
    print('end',len(rows),'seeds',len(fractional),'other',round(clock()-start,2),flush=True)
    if stop:return
    require(len(rows)==88117 and len(fractional)==44 and set(rows)|set(fractional)==set(range(88161)),'row inventory')
    report=dict(commit=COMMIT,columns=['row','kind','points','edges','cells'],kinds=['closure','dnf','dag','table'],
                exceptions=sorted(fractional),rows=[rows[i] for i in sorted(rows)])
    path=Path('records/audit6.json.gz')
    result=gzip.compress(canon(report)+b'\n',compresslevel=9,mtime=0)
    if path.exists():require(gzip.decompress(path.read_bytes())==gzip.decompress(result),'audit results disagree')
    else:path.write_bytes(result)
    print('points',sum(x[2] for x in rows.values()),'edges',sum(x[3] for x in rows.values()),flush=True)
if __name__=='__main__':
    require(__debug__,'do not use -O')
    run(*map(int,sys.argv[1:]))
