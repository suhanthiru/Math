"""Exact edge-localized sign checks. Combine with a full moment replay."""
import gzip,sys,hashlib,json
from pathlib import Path
from fractions import Fraction as Q
from standalone import tally,require,hscore
from itertools import combinations
from collections import Counter

def independent(W):
    u=Counter()
    for k,v,w in W['atoms']:
        if k not in (3,4):continue
        t=dict(zip(combinations(range(k),2),v,strict=True))
        def g(i,j):return t[min(i,j),max(i,j)]
        for (i,j),x in t.items():
            a=[g(i,z)-g(j,z) for z in range(k) if z!=i and z!=j]
            u[x]+=w*(k-2)*a[0]*a[-1]
    return u
def check(path):
    raw=Path(path).read_bytes()
    if path.endswith('.gz'):raw=gzip.decompress(raw)
    W=json.loads(raw)
    n=Q(W['Nnum'],1<<W['ZQ'])
    print('raw sha256',hashlib.sha256(raw).hexdigest(),'kernel',W['d1'],W['d2'],'N',n,float(n),flush=True)
    P=tally(W);a,D,Z=P
    b=independent(W)
    require(all(a.get(t,0)==b.get(t,0) for t in set(a)|set(b)),'edge totals disagree')
    a=b
    lo=min(a,key=a.get)
    print('distinct',len(a),'positive',sum(x>0 for x in a.values()),'negative',sum(x<0 for x in a.values()),
          'B0',float(hscore(P,0)),'B1',float(hscore(P,1)),flush=True)
    print('least beta at',Q(lo,D),'equals',Q(a[lo],Z),'=',float(Q(a[lo],Z)))
    require(min(a.values())>=0,'negative atomic edge weight')
    require(n>=43,'objective below target')
    print('PASS arbitrary h. Kernel matrices require separate replay.')
if __name__=='__main__':check(sys.argv[1])
