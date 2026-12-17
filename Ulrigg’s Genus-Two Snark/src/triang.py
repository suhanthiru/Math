"""Generate simple torus triangulations, and test three types of openings.

Every job starts the same search and partitions the branches at the FIRST
node reaching the threshold or higher. This includes jumps by three.
Blocks report results at and above the threshold. Pre-threshold counts are
duplicated across workers, and are counted once. A positive hit aborts a
negative report and saves the row for separate examination.
"""
from run import BIN, OUT, ROOT, DATA, exe, check
from concurrent.futures import ThreadPoolExecutor,as_completed
import argparse, ast, hashlib, json, re, subprocess, time
from collections import Counter
from functools import reduce
from operator import xor

SEED=DATA/'genus1.alpha'
PUBLISHED=dict(enumerate([1,4,24,112,511,2285,9854,41874,175130,725608,2979238],7))
SHA='d67449cb5596e85d52ed74dba61e074805fa3ed0037ecea3f76ebe3bb0da27aa'
KEYS='covered trials pairs wheels paints fallbacks hits'.split()

def seeds():
    raw=SEED.read_bytes()
    check(hashlib.sha256(raw).hexdigest()==SHA)
    keys=set()
    for line in raw.decode().splitlines():
        n,rows=line.split()
        n=int(n)
        nbr=[[ord(c)-97 for c in r] for r in rows.split(',')]
        check(7<=n<=10 and len(nbr)==n and sum(map(len,nbr))==6*n)
        flags=[]
        for x,r in enumerate(nbr):
            check(len(set(r))==len(r)>=4 and x not in r)
            for i,y in enumerate(r):
                check(x in nbr[y])
                z=r[(i+1)%len(r)]
                check(nbr[y][nbr[y].index(x)-1]==z)
                check(len(set(r)&set(nbr[y]))>=3)
                flags.extend([(x,y,1),(x,y,-1)])
        def code(x,y,s):
            queue=[(x,y)]; out=[]
            ranks={x:0}
            for v,u in queue:
                a=nbr[v];j=a.index(u)
                for k in range(len(a)):
                    w=a[(j+s*k)%len(a)]
                    if w not in ranks:
                        queue.append((w,v))
                        ranks[w]=len(ranks)
                    out.append(ranks[w])
                out.append(-1)
            check(len(queue)==n)
            return tuple(out)
        keys.add(min(code(*f) for f in flags))
    check(len(keys)==len(raw.splitlines())==21)
    return raw

def build(name):
    BIN.mkdir(exist_ok=True)
    cmd=['rustc','--edition','2021','-C','target-cpu=native','-O','-C','overflow-checks=on',
         str(ROOT/'src'/(name+'.rs')),'-o',exe(name)]
    subprocess.run(cmd,check=True)

def parse(stderr,n):
    doc=stderr.decode().splitlines()
    sig=[]
    for i in (n,n-1):
        tag,z,a,b=doc.pop(0).split()
        check(tag=='sig' and int(z)==i)
        sig.append([int(a),int(b)])
    t=dict(s.split('=') for s in doc.pop(0).split())
    check(list(t)==KEYS)
    stats={k:int(t[k]) for k in KEYS}
    m=[]
    for i in range(7,n+1):
        v,z,*row=doc.pop(0).split()
        check(v=='V' and int(z)==i)
        m.append(int(row[-1].split('=')[1]))
    last,=doc
    mo=re.fullmatch(r'vertices=(\d+) count=(\d+) hist=(\[.*?\]) prefixes=(\d+) elapsed=.+',last)
    v,c,h,b=mo.groups()
    check(int(v)==n and int(c)==m[-1])
    return dict(min5=m,stats=stats,sig=sig,prefixes=int(b),hist=ast.literal_eval(h))

def validate(d,n):
    m=d['min5']
    h=d['hist']
    t=d['stats']
    check(len(m)==n-6 and len(h)>=n+1 and sum(h)==m[-1] and sum(h[n+1:])==0)
    check(m[-2]+m[-1]==t['covered'] and t['trials']==3*n*m[-1])
    check(0<=t['pairs']<=t['trials'] and 0<=t['wheels']<=5*(n-1)*m[-2])
    check(0<=t['fallbacks']<=t['trials']+t['pairs']+t['wheels'])
    check(t['hits']==0)
    check(len(d['sig'])==2 and all(len(p)==2 for p in d['sig']))

def summarize(rows,n,threshold):
    for d in rows:
        validate(d,n)
        check(d['prefixes']==rows[0]['prefixes'])
    m=[]
    for i,vals in enumerate(zip(*(d['min5'] for d in rows)),7):
        if i<threshold:
            check(len(set(vals))==1)
            m.append(vals[0])
        else:
            m.append(sum(vals))
        if i in PUBLISHED:
            check(m[-1]==PUBLISHED[i],f'known count, v={i}')
    stats={k:sum(d['stats'][k] for d in rows) for k in KEYS}
    sig=[[sum(a for a,b in s)%(1<<64),reduce(xor,(b for a,b in s))]
         for s in zip(*(d['sig'] for d in rows))]
    h=list(map(sum,zip(*(d['hist'] for d in rows))))
    out=dict(min5=m,stats=stats,sig=sig,prefixes=rows[0]['prefixes'],hist=h)
    validate(out,n)
    return out

def filename(name,n):
    return OUT/f'{name}{n}.json'

def verify(name,n):
    seeds()
    doc=json.loads(filename(name,n).read_bytes())
    check(doc['n']==n and doc['name']==name and doc['threshold']<n)
    check(len(doc['rows'])==doc['jobs']>=1)
    if len(doc['rows'])>1:check(doc['threshold']>0)
    check([d['index'] for d in doc['rows']]==list(range(doc['jobs'])))
    report=summarize(doc['rows'],n,doc['threshold'])
    check(report==doc['sum'])
    print(name,n,report,flush=True)
    return report

def run(name,n,threshold,parts,workers,resume=False,no_build=False):
    raw=seeds()
    check(8<=n<=21 and 0<=threshold<n and parts>0 and (parts==1 or threshold>0))
    OUT.mkdir(exist_ok=True)
    BIN.mkdir(exist_ok=True)
    if not no_build:build(name)
    mode=24
    base=dict(name=name,n=n,threshold=threshold,jobs=parts,mode=mode)
    stamp=hashlib.sha256(json.dumps(base).encode()+raw+
             b''.join((ROOT/'src'/p).read_bytes() for p in (
               [name+'.rs','rainbow.rs'] if name=='triang' else [name+'.rs']))).hexdigest()
    cache=BIN/f'{name}{n}-{stamp}'
    cache.mkdir(exist_ok=True)
    start=time.time()
    def block(i):
        path=cache/f'{i}.json'
        if resume and path.is_file():
            d=json.loads(path.read_bytes())
            check(d['index']==i)
            validate(d,n)
            return d
        r=subprocess.run([exe(name),*map(str,(n,mode,threshold,i,parts))],input=raw,capture_output=True)
        if r.stdout or r.returncode:
            (cache/f'{i}.err').write_bytes(r.stdout+b'\n'+r.stderr)
            raise RuntimeError(f'Check {cache}/{i}.err')
        d=dict(index=i,**parse(r.stderr,n))
        validate(d,n)
        tmp=path.with_suffix('.part')
        tmp.write_text(json.dumps(d)+'\n')
        tmp.replace(path)
        return d
    pairs=[]; total=total2=0
    with ThreadPoolExecutor(workers) as pool:
        tasks=[pool.submit(block,i) for i in range(parts)]
        for f in as_completed(tasks):
            d=f.result()
            pairs.append(d)
            total+=d['min5'][-1]
            total2+=d['min5'][-2]
            if len(pairs)%5==0 or len(pairs)<=3 or len(pairs)==parts:
                print(name,n,len(pairs),'/',parts,total2,total,round(time.time()-start,1),'s',flush=True)
    pairs.sort(key=lambda d:d['index'])
    doc=dict(**base,sum=summarize(pairs,n,threshold),rows=pairs)
    out=filename(name,n)
    if out.is_file() and json.loads(out.read_bytes())!=doc:
        check(json.loads(out.read_bytes())['sum']==doc['sum'],'inconsistent previous run')
        print('Changed partition, identical totals.')
    out.write_text(json.dumps(doc,indent=1)+'\n')
    verify(name,n)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int)
    p.add_argument('--name',default='triang',choices=['triang','independent'])
    p.add_argument('--threshold',type=int,default=0)
    p.add_argument('--parts',type=int,default=1)
    p.add_argument('-j',type=int,default=4)
    p.add_argument('--no-build',action='store_true')
    p.add_argument('--resume',action='store_true')
    p.add_argument('--records',action='store_true')
    a=p.parse_args()
    if a.records:verify(a.name,a.n)
    else:run(a.name,a.n,a.threshold,a.parts,a.j,a.resume,a.no_build)
