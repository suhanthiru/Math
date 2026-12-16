"""Factor existing unit traces. The output still uses just F, M, A, R.

All proof optimizations are untrusted and are checked by verify.py before
use. This script never consults a SAT solver or the discovery state.
"""
from pathlib import Path
import argparse,gzip,json,sys,time,gc,hashlib
from collections import Counter
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify import state,menu,leaf,need

def reduce_proof(data,caching=True,selective=False):
    old=data['lines']
    x,_=state(data['case'],data['order'],data['rule'])
    db=[]
    records=[]
    original=[]
    seen={}
    root={}
    shorter={}
    uses = Counter()
    if selective:
        for r in old:
            if r[0]=='R':
                uses.update(r[2])

    def add(c,r):
        if c in seen:return seen[c]
        k=len(db)
        db.append(c);records.append(r)
        seen[c]=k
        if len(c)==1:root[next(iter(c))]=k
        return k

    def project(k,old_index):
        # Resolve away available permanent units once. All descendants
        # now use the smaller clause and never repeat those unit steps.
        if not caching:return k
        tag=shorter.get(k)
        if tag is not None:
            if tag[0]==len(root):return tag[1]
            src=tag[1]
        else:src=k
        q=db[src]
        if len(q)<2:return src
        remove=[]
        for l in q:
            if l in root:
                src=root[l];remove=[];break
            if -l in root:remove.append(l)
        if remove:
            s=q.difference(remove)
            if not selective or len(s)<=1 or (uses[old_index]-1)*len(remove)>=2*len(s)+4:
                src=add(s,['R',sorted(s),[root[-l] for l in remove]+[src]])
        shorter[k]=len(root),src
        return src

    def derive(c,refs):
        # When a premise is strengthened it can terminate propagation
        # earlier. Keep only the part that led to the first contradiction.
        for l in c:
            if l in root:return root[l]
        false=set(c)
        steps=[]
        for j in refs:
            k=project(original[j],j)
            if not db[-1]:return len(db)-1
            lits=db[k]-false
            if not lits:
                used=[k]
                involved=set(db[k])
                for f,r in reversed(steps):
                    if f not in involved:continue
                    involved.remove(f)
                    involved.update(db[r]-{-f})
                    used.append(r)
                need(involved<=c,'failure to strengthen conclusion')
                used.reverse()
                return add(frozenset(involved),['R',sorted(involved),used])
            need(len(lits)==1,'invalid old hint')
            l=next(iter(lits))
            if -l not in false:
                false.add(-l);steps.append((-l,k))
        raise ValueError('missing contradiction')

    for r in old:
        if r[0]=='R':
            k=derive(frozenset(r[1]),r[2])
        else:
            c=menu(x,data['rule'],r[1],r[2]) if r[0]=='M' else frozenset(r[1])
            k=add(c,r)
        original.append(k)
        if not db[k]:break
    need(not db[k],'nonempty final clause')
    # Backward reachable subset only.
    keep={k}
    for k in reversed(range(k+1)):
        if k in keep and records[k][0]=='R':
            keep.update(records[k][2])
    numbers={k:j for j,k in enumerate(sorted(keep))}
    final=[]
    for k in numbers:
        r=records[k]
        if r[0]=='R':r=['R',r[1],[numbers[j] for j in r[2]]]
        final.append(r)
    return {**data,'lines':final}

def stats(d):
    z=d['lines']
    return len(z),sum(len(r[2]) for r in z if r[0]=='R'),sum(len(r[1]) for r in z if r[0]=='R')

def one(path,dest,rounds,selective):
    start=time.perf_counter()
    blob=path.read_bytes()
    data=json.loads(gzip.decompress(blob))
    log=[(len(blob),stats(data))]
    for j in range(rounds):
        z=reduce_proof(data,caching=True,selective=selective)
        next_blob=gzip.compress(json.dumps(z,separators=(',',':')).encode('ascii'),6,mtime=0)
        log.append((len(next_blob),stats(z)))
        if len(next_blob)>=len(blob):break
        data=z
        blob=next_blob
        gc.collect()
    counts=leaf(data)
    dest.mkdir(exist_ok=True,parents=True)
    out=dest/path.name
    if not out.exists() or len(blob)<out.stat().st_size:
        stage=out.with_suffix('.pending')
        stage.write_bytes(blob)
        stage.replace(out)
    print(data['case'],log,dict(counts),round(time.perf_counter()-start,3),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('files',nargs='*',type=Path)
    p.add_argument('--src',type=Path,default=HERE/'trimmed')
    p.add_argument('--out',type=Path,default=HERE/'factored')
    p.add_argument('--rounds',type=int,default=1)
    p.add_argument('--selective',action='store_true')
    p.add_argument('--min-bytes',type=int,default=0)
    p.add_argument('--skip',action='store_true')
    args=p.parse_args()
    paths=args.files or sorted(args.src.glob('T*.json.gz'),key=lambda f:f.stat().st_size)
    for path in paths:
        if path.stat().st_size<args.min_bytes:continue
        if args.skip and (args.out/path.name).exists():continue
        one(path,args.out,args.rounds,args.selective)
        gc.collect()
