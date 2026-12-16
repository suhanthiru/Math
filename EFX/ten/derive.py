"""Untrusted transformer. Derive all nondefinitional graph clauses from
literal partial reallocations and simple monotonicity. No solver required.
The resulting proof only needs pure.py and the independent Lean replayer.
"""
from pathlib import Path
from itertools import permutations
from collections import Counter
import json,gzip,sys,time,gc,argparse
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import verify as discovery
from pure import items,orders,N,gt,menu,state,leaf,normalize,arithmetic,propagate,need

def submasks(m):
    v=m
    while v:
        yield v
        v=(v-1)&m

def owner_string(y,mask):
    code=''.join(next((str(i) for i in N if (y[i]>>g)&1),'4') for g in range(10))
    return code+(format(mask,'x') if mask else '')

def hint(q,db):
    false=set(q)
    prior=[]
    while True:
        old=len(prior)
        for k,r in enumerate(db):
            remain=r-false
            if not remain:
                involved=set(r)
                used=[k]
                for z,j in reversed(prior):
                    if z not in involved:continue
                    used.append(j)
                    involved.remove(z)
                    involved.update(db[j]-{-z})
                need(involved<=q,'propagation dependencies')
                result=used[::-1]
                need(propagate(sorted(q),result,db)==q,'bad hint')
                return result
            if len(remain)==1:
                f=-next(iter(remain))
                if f not in false:
                    false.add(f)
                    prior.append((f,k))
        if len(prior)==old:return None

def prepare(code,pivot,rule,want):
    x,primary=state(code,pivot,rule)
    db=[];records=[];mapping={}
    def add(c,r):
        if c is not None and c not in mapping:
            mapping[c]=len(db)
            db.append(c)
            records.append(r)
    for c in sorted(primary,key=lambda v:sorted(v)):
        add(c,['F',sorted(c)])
    def bid(y,gate=0):
        if y==x:return
        mask=0 if gate else sum(1<<i for i in N if y[i]!=x[i])
        owner=owner_string(y,mask)
        add(menu(x,rule,owner,gate),['M',owner,gate])
    # Giving just one singleton to the first agent is a real EFX0 move.
    if rule==7:
        for gate,p in enumerate(orders,2):
            for bit in items[1023-x[p[0]]]:
                y=[0]*4;y[p[0]]=bit
                bid(y,gate)
    # Comparisons to a subset follow by positivity from comparisons to
    # the set. Include all one-item inclusions inside X_j plus the free good.
    for i in N:
        for old in x:
            full=old|512
            for small in submasks(full):
                if small==x[i]:continue
                for g in items[full-small]:
                    large=small+g
                    if large==x[i]:continue
                    pair=normalize([gt(i,x[i],small),gt(i,large,x[i])])
                    if pair is not None:
                        z=sorted(pair)
                        add(arithmetic(z,[1]*len(z)),['A',z])
    # All simple paths, including length zero. These are unconditional
    # competitor records. No edge or reachability assumption is imposed.
    for n in range(1,5):
        for p in permutations(N,n):
            y=x.copy()
            for i,j in zip(p,p[1:]):y[i]=x[j]
            for w in submasks(x[p[0]]|512):
                y[p[-1]]=w
                bid(y)
    for c in sorted(want,key=lambda v:(len(v),sorted(v))):
        if c in mapping:continue
        ids=hint(c,db)
        if ids is None:
            raise ValueError((code,'failed to derive',sorted(c)))
        add(c,['R',sorted(c),ids])
    # Trim to what the original proof actually referenced.
    use={mapping[c] for c in want}
    for k in reversed(range(len(db))):
        r=records[k]
        if k in use and r[0]=='R':
            use.update(r[2])
    shift={k:i for i,k in enumerate(sorted(use))}
    out=[]
    for k in shift:
        r=records[k]
        if r[0]=='R':r=['R',r[1],[shift[j] for j in r[2]]]
        out.append(r)
    return out,{c:shift[mapping[c]] for c in want}

def expand(data):
    header=(data['case'], data['order'], data['rule'])
    targets={frozenset(r[1]) for r in data['lines'] if r[0]=='F'}
    extra,where=prepare(*header,targets)
    remap=[]
    stats=Counter(r[0] for r in extra)
    for r in data['lines']:
        if r[0]=='F':
            remap.append(where[frozenset(r[1])])
        else:
            if r[0]=='R':r=['R',r[1],[remap[j] for j in r[2]]]
            remap.append(len(extra))
            extra.append(r)
    return {**data,'lines':extra},stats

def prove(input,out):
    t=time.perf_counter()
    raw=gzip.decompress(input.read_bytes())
    d=json.loads(raw)
    del raw
    z,stats=expand(d)
    del d
    gc.collect()
    leaf(z)
    out.mkdir(exist_ok=True,parents=True)
    name=out/input.name
    stage=name.with_suffix('.pending')
    with stage.open('wb') as stream,gzip.GzipFile(fileobj=stream,mode='wb',mtime=0,filename='',compresslevel=6) as f:
        f.write(json.dumps({k:v for k,v in z.items() if k!='lines'},separators=(',',':')).encode('ascii')[:-1])
        f.write(b',"lines":[')
        for i,r in enumerate(z['lines']):
            if i:f.write(b',')
            f.write(json.dumps(r,separators=(',',':')).encode('ascii'))
        f.write(b']}')
    if name.exists() and name.stat().st_size<=stage.stat().st_size:
        stage.unlink()
    else:stage.replace(name)
    print(input,dict(stats),len(z['lines']),name.stat().st_size,round(time.perf_counter()-t,3),flush=True)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('files',nargs='*',type=Path)
    p.add_argument('--src',type=Path,nargs='+',default=[HERE/'trimmed',HERE/'factored'])
    p.add_argument('--out',type=Path,default=HERE/'certified')
    p.add_argument('--skip',action='store_true')
    p.add_argument('--check',help='Test every contextual clause for these cases or all')
    p.add_argument('--limit',type=int,default=1000)
    a=p.parse_args()
    if a.check:
        codes=sorted(discovery.cases) if a.check=='all' else a.check.split(';')
        for c in codes:
            x,facts=discovery.state(c,4,7)
            es,ids=prepare(c,4,7,facts)
            print('verified implications',c,len(facts),len(es),flush=True)
        return
    if a.files:paths=a.files
    else:
        choices={}
        for folder in a.src:
            for f in folder.glob('T*.json.gz'):
                if a.skip and (a.out/f.name).exists():continue
                if f.name not in choices or f.stat().st_size<choices[f.name].stat().st_size:
                    choices[f.name]=f
        paths=sorted(choices.values(),key=lambda f:f.stat().st_size)
    for file in paths[:a.limit]:
        prove(file,a.out)
        gc.collect()
if __name__=='__main__':main()
