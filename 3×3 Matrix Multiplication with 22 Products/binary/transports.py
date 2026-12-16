"""Elementary improvements to six entries of the imported row table over F2.
Input only the unconditional data for classes 0,...,494.
Build: python transports.py --generate. Replay: python transports.py.
"""
from geo import *
import json,hashlib,sys
ROOT=Path(__file__).resolve().parent
rows=[tuple(map(int,l.split()))for l in (ROOT/'classes.tsv').read_text(encoding='utf-8-sig').splitlines()]
mono={399:244,403:218,405:207,409:237,452:384}
path=ROOT/'six.json'
def transporter(src,allowed):
    """Map the source dual basis into the target one. Maps are P D Q or their transposes."""
    d=rows[src][2:]
    req=set(allowed)
    for p in GL:
        ds=[mul(p,x)for x in d]
        for q in GL:
            if mul(ds[0],q)not in req and tr(mul(ds[0],q))not in req:continue
            im=[mul(x,q) for x in ds]
            if all(y in req for y in im):return [src,p,q,0]
            if all(tr(y) in req for y in im):return [src,p,q,1]
    raise ValueError((src,req))
def kernel(d,u):
    return {x for i,x in enumerate(span(d)) if not dot(i,u)}
def build():
    data={}
    for t,s in mono.items():data[str(t)]=transporter(s,span(rows[t][2:]))
    # For the 31 hyperplanes, sort by the rank counts of all 15 points.
    def invariant(v):return tuple(sorted(map(rank,v)))
    d=rows[375][2:]
    groups=defaultdict(list)
    for i,b,*a in rows:
        if len(a)==4:groups[invariant(span(a))].append(i)
    res=[]
    for u in range(1,32):
        k=kernel(d,u)
        for s in groups[invariant(k)]:
            try:v=transporter(s,k)
            except ValueError:continue
            res.append(v);break
        else:raise AssertionError(u)
    data['375']=res
    path.write_text(json.dumps(data,indent=1)+'\n',encoding='ascii')
def check(w,v):
    src,p,q,t=w
    assert 0<=src<495 and p in GL and q in GL and t in (0,1)
    d=rows[src][2:]
    v=set(v)
    assert all((tr if t else int)(mul(p,mul(x,q)))in v for x in d)
    return rows[src][1]
def audit():
    assert len(rows)==496 and all(i==r[0] for i,r in enumerate(rows))
    assert hashlib.sha256((ROOT/'classes.tsv').read_bytes().replace(b'\r\n',b'\n')).hexdigest()=='ca3a67d2d2a8def81a10733c29ca5e59e1ca0923159f574901cb55c49880b054'
    d=json.loads(path.read_text())
    for i in mono:
        b=check(d[str(i)],span(rows[i][2:]))
        assert b==rows[i][1]+1
        print('F2 class',i,'at least',b,'by containment from',d[str(i)][0])
    assert len(d['375'])==31
    cap=[17-check(w,kernel(rows[375][2:],u))for u,w in enumerate(d['375'],1)]
    assert sum(max(c,0) for c in cap)==14
    print('F2 class 375 at least 18. At length 17, capacities',dict(Counter(cap)),'sum of positive parts 14.')
if __name__=='__main__':
    if '--generate' in sys.argv:build()
    audit()

