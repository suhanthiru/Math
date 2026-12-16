"""Verify a common-bottom-block extension certificate for four agents.
Only the signed comparison, arithmetic and propagation primitives are shared
with the main proof. The old bundles are abstract, individually labelled objects.
"""
import gzip,hashlib,json,sys
from pathlib import Path
from collections import Counter
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify import gt,need,normalize,arithmetic,propagate,ints

def tests(k,word):
    need(type(word)==str and len(word)==4+k and sorted(word[:4])==list('0123')
         and set(word[4:])<=set('0123'),'not an old permutation plus extra assignment')
    y=[sum(1<<t for t,c in enumerate(word) if c==str(i)) for i in range(4)]
    c=[]
    for i in range(4):
        # Every agent keeps its old utility, handling targets with no extras.
        if (1<<i)!=y[i]:c.append(gt(i,1<<i,y[i]))
        # At a target with extras it suffices to test each new deletion.
        for h in range(4,4+k):
            j=int(word[h])
            if i!=j:c.append(gt(i,y[j]-(1<<h),y[i]))
    return normalize(c)

def check(p):
    raw=gzip.decompress(p.read_bytes())
    d=json.loads(raw)
    need(type(d)==dict and set(d)=={'bottom','lines'},'format')
    k=d['bottom']
    need(type(k)==int and 1<=k<=6,'block size')
    need(p.name==f'bottom{k}.json.gz','filename')
    facts={frozenset({gt(i,1<<i,1<<j)}) for i in range(4) for j in range(i)}
    facts.update(frozenset({gt(0,16<<g,32<<g)}) for g in range(k-1))
    cs=[];cnt=Counter()
    for r in d['lines']:
        need(type(r)==list and r,'record')
        t=r[0]
        if t=='F' and len(r)==2:
            c=ints(r[1]);need(c in facts,'context')
        elif t=='M' and len(r)==3 and r[2]==0:
            c=tests(k,r[1])
        elif t=='A' and len(r) in (2,3):
            c=arithmetic(r[1],r[2] if len(r)==3 else [1]*len(r[1]))
        elif t=='R' and len(r)==3:
            c=propagate(r[1],r[2],cs)
        else:raise ValueError('invalid record')
        need(c is not None and not any(-l in c for l in c),'tautology')
        cs.append(c);cnt[t]+=1
    need(cs and not cs[-1],'missing contradiction')
    print('PASS',k,'common bottom goods',dict(cnt),hashlib.sha256(raw).hexdigest())

if __name__=='__main__':
    paths=list(map(Path,sys.argv[1:])) or sorted((HERE/'corollaries').glob('bottom*.json.gz'))
    need(paths,'no certificates')
    for file in paths:check(file)
