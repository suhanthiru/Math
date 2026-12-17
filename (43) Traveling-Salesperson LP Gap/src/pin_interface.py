"""Pin the structural test before any pricing. All denominators are explicit."""
from pathlib import Path
import gzip,hashlib,json,math,collections

def save(name,values):
    data=''.join(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n' for x in values).encode()
    p=Path('data/interface')/name
    p.parent.mkdir(exist_ok=True,parents=True)
    if p.exists() and p.read_bytes()!=data:raise ValueError('pin disagreement',p)
    p.write_bytes(data)
    print(p,len(values),'points',sum(len(x['ports']) for x in values),'queries',
          hashlib.sha256(data).hexdigest(),flush=True)

def record(name,n,d,E):
    E=sorted((min(a,b),max(a,b),w) for a,b,w in E)
    g=math.gcd(d,*(w for a,b,w in E))
    cnt=collections.Counter(x for a,b,w in E for x in (a,b))
    return dict(id=name,n=n,den=d//g,x=[[a,b,w//g] for a,b,w in E],
                ports=[a for a in range(n) if cnt[a]==3])

def theta(h):
    n=6; E=[];groups=[]
    for i in (0,3):
        E.extend((i+j,i+(j+1)%3,1) for j in range(3))
    for i in range(3):
        p=[i,*range(n,n+h-1),i+3]
        n+=h-1;groups.append(p)
        E.extend((a,b,2) for a,b in zip(p,p[1:]))
    r=record('theta-'+str(h),n,2,E)
    # Each theta edge has length 8n before the off-diagonal addition of 1.
    r.update(h=h,paths=groups,LP=3*h*8*n+n,tour=(4*h-2)*8*n+n)
    return r

def main():
    control=[theta(64)]
    for k in (5,7,8,9):
        t=json.loads(Path(f'cert/seed{k}.json').read_text())
        control.append(record(f'seed{k}',t['n'],t['d'],t['edges']))
    save('control.jsonl',control)
    tests=[];seen=set();cnt=collections.Counter();hashes={}
    for family in ('random','splice','ports','stretch'):
        path=Path(f'cert/search_{family}.jsonl.gz')
        hashes[str(path)]=hashlib.sha256(path.read_bytes()).hexdigest()
        with gzip.open(path,'rt') as f:
            batch={}
            for i,line in enumerate(f):
                r=json.loads(line)
                p=record(family+'-'+str(i),r['n'],r['den'],r['x'])
                key=json.dumps((p['n'],p['den'],p['x']))
                batch.setdefault(key,[]).append(r['force'])
                if r['force'] or key in seen:continue
                if not p['ports']:continue
                seen.add(key)
                tests.append(p)
                cnt[family]+=1
            if any(sorted(q)!=[False,True] for q in batch.values()):raise ValueError(family)
    save('test.jsonl',tests)
    print('inputs',dict(cnt),'unique by labelled edge vector','hashes',hashes)
if __name__=='__main__':main()
