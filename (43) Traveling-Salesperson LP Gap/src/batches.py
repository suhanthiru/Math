"""Reproducible large quartic batches. Uses only standard Python plus the named C tools.

Discovery: genquarticg -cg n [res/mod] graph-file, then colorbase.
Replay: use saved gzip inputs, check all local witnesses, verify labelled graph
count by independent canonicalization and the fixed-degree recurrence.
No graph marked extra is accepted by this layer. The separate repair checker
must account for every graph in each extra stream.
"""
import argparse,tempfile,gzip,json,os,re,subprocess,hashlib,shutil,time
from pathlib import Path
from collections import Counter
from math import factorial
from quartic import connected
from cover import require

root=Path('.work').resolve()
large=root/'large'
cert=Path('cert/large')
data=Path('data/quartic')
for d in large,cert,data:d.mkdir(parents=True,exist_ok=True)
options={}
def run(program,*args):
    start=time.perf_counter()
    command=[root/(program+('.exe' if os.name=='nt' else '')),*map(str,args)]
    p=subprocess.run(command,check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,**options)
    z=p.stdout.decode('ascii').strip()
    print(program,z.split('\n')[0],p.stderr.decode(errors='replace').strip()[:240],
          round(time.perf_counter()-start,2),flush=True)
    return z

def digest(F,dest=None):
    h=hashlib.sha256()
    while buf:=F.read(1024**2):
        h.update(buf)
        if dest:dest.write(buf)
    return h.hexdigest()

def copy(file,arc,create):
    if create:
        with file.open('rb') as s,arc.open('wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=2) as g:
            h=digest(s,g)
        with gzip.open(arc,'rb') as g:require(h==digest(g),'archive mismatch',arc)
    else:
        with gzip.open(arc,'rb') as g,file.open('wb') as s:h=digest(g,s)
    return h
def same(path,obj,create):
    if create:path.write_text(json.dumps(obj,sort_keys=True)+'\n',encoding='ascii')
    else:require(json.loads(path.read_text())==obj,path,obj)
def name(n,i,parts):
    return f'q{n}_{i:02d}of{parts:02d}'
def batch(a,i):
    n,parts=a.n,a.parts
    base=name(n,i,parts)
    meta=cert/(base+'.json')
    report=large/(base+'.json')
    if a.resume and report.exists() and meta.exists():
        print('prior batch',base);return
    print('BEGIN',base,flush=True)
    with tempfile.TemporaryDirectory(prefix='qt_',dir=root) as folder:
        T=Path(folder).resolve()
        require(T.parent==root and T.name.startswith('qt_'))
        G=T/'graphs.g6';cols=T/'colors.dat'
        if a.create:
            if a.local:
                require(parts==1)
                G=root/f'q{n}.g6'
            else:run('genquarticg','-cg',n,*([f'{i}/{parts}'] if parts>1 else []),G)
        labels=copy(G,data/(base+'.g6.gz'),a.create)
        print('GRAPH_INPUT',base,G.stat().st_size,labels,flush=True)
        if a.create:run('colorbase',n,G,cols)
        answers=copy(cols,cert/(base+'.col.gz'),a.create)
        extra=large/(base+'.extra')
        z=run('check_color',n,G,cols,extra)
        info={key:int(val) for key,val in re.findall(r'(\w+)=(\d+)',z) if key!='seconds'}
        require(info['n']==n and sum(info[t] for t in ('proper','split','skipped','extra'))==info['graphs'])
        with extra.open('rb') as f:
            require(sum(1 for s in f)==info['extra'])
        h,*rows=run('fastcanon',n,G,large/base,2000000000,a.seed).splitlines()
        freq={}
        for row in rows:
            code,x,k=row.split()
            require(code=='aut' and x not in freq and 0<int(x)<=factorial(n) and int(k)>0 and not factorial(n)%int(x))
            freq[x]=int(k)
        require(sum(freq.values())==info['graphs']==int(h.split()[2].split('=')[1]))
        info.update(orders=freq,sha256_graphs=labels,sha256_colors=answers,
                    sha256_extra=hashlib.sha256(extra.read_bytes()).hexdigest())
        same(meta,info,a.create)
        report.write_text(json.dumps(dict(seed=a.seed,**info),sort_keys=True)+'\n')
        print('BATCH_OK',base,{k:info[k] for k in ('graphs','proper','split','skipped','extra')},flush=True)
def finish(a):
    n=a.n
    names=[name(n,i,a.parts) for i in range(a.parts)]
    counts=Counter();freq=Counter()
    for base in names:
        row=json.loads((large/(base+'.json')).read_text())
        require(row.pop('seed')==a.seed)
        same(cert/(base+'.json'),row,False)
        counts.update({key:row[key] for key in ('graphs','proper','split','skipped','extra')})
        freq.update(row['orders'])
    # Distinct digests across every shard. Hash collisions can only prevent
    # this check succeeding. They cannot cause acceptance of a duplicate.
    count=0
    for b in range(32):
        v=run('fastcanon','-check',*(large/(base+f'.{b:02d}') for base in names))
        require(v.split()[0]=='DISTINCT')
        count+=int(v.split()[1])
    require(count==counts['graphs']==sum(freq.values()))
    labelled=sum(factorial(n)//int(v)*c for v,c in freq.items())
    require(labelled==connected(n),labelled,connected(n))
    same(cert/f'quartic{n}.json',dict(n=n,parts=a.parts,seed=a.seed,orders=dict(freq),
                                      labelled=labelled,**counts),a.create)
    print('COVERAGE_OK',n,'connected labelled',labelled,dict(counts),flush=True)
if __name__=='__main__':
    t=argparse.ArgumentParser()
    t.add_argument('n',type=int)
    t.add_argument('--parts',type=int,default=1)
    t.add_argument('--seed',type=int,default=0)
    t.add_argument('--indices',type=int,nargs='+')
    t.add_argument('--create',action='store_true',help='generate instead of replay')
    t.add_argument('--local',action='store_true',help='use complete existing .work/qN.g6 with --create')
    t.add_argument('--resume',action='store_true')
    t.add_argument('--finish',action='store_true',help='coverage check across finished batches only')
    t.add_argument('--all',action='store_true',help='finish after making or checking batches')
    a=t.parse_args()
    if not a.finish:
        for i in a.indices or range(a.parts):
            require(0<=i<a.parts)
            batch(a,i)
    if a.all or a.finish:finish(a)
