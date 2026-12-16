"""Classical construction and independent literal 7! check, stdlib only."""
import hashlib, json
from pathlib import Path
from fractions import Fraction
from itertools import combinations as choose, combinations_with_replacement as multisets, permutations, product
from functools import cache

def cyclic(t):
    return len(set(t)) == 3 or any(t.count(i) == 2 and (i+1)%3 in t for i in range(3))

def construction():
    assert not any(all(map(cyclic, choose(q,3))) for q in multisets(range(3),4))
    assert Fraction(sum(map(cyclic, product(range(3),repeat=3))),27)==Fraction(5,9)
    for m in range(1,11):
        assert sum(map(cyclic,choose(list(range(3))*m,3))) == m**3+3*m*m*(m-1)//2
    print("Cyclic construction: all 15 colour multisets pass. Exactly 15/27 = 5/9.")

@cache
def index(n):
    return {e:i for i,e in enumerate(choose(range(n),3))}
@cache
def restrict(h,n,p):
    return sum(((h>>index(n)[tuple(sorted(e))])&1)<<i for i,e in enumerate(choose(p,3)))
def free(h,n):
    return all(restrict(h,n,q)!=15 for q in choose(range(n),4))
@cache
def canon(h,m,k):
    return min(restrict(h,m,tuple(range(k))+p) for p in permutations(range(k,m)))
def catalogue(m,k,t):
    return sorted({canon(h,m,k) for h in range(1<<len(index(m)))
                   if free(h,m) and restrict(h,m,tuple(range(k)))==t})
def audit():
    raw=Path('jeong/certificate/K4_turan_order7_certificate.json').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625'
    c=json.loads(raw)
    m=c['scale']
    tau=c['stationarity']['tau_numerator']
    assert c['stationarity']['tau_denominator']==m*m
    h=c['example_maximizing_raw_mask']
    assert free(h,7)
    blocks={}
    def add(k,t,flags,f):
        if not f: return
        assert all(len(z)==len(flags) for z in f)
        blocks[k,t]={a:b for a,b in zip(flags,zip(*f))}
    for meta,f in zip(c['order6_blocks'],c['order6_factors_by_block']):
        if not f: continue
        assert (meta['s'],meta['l'])==(4,5)
        add(4,meta['sigma'],meta['flags'],f)
    for k,t,key in [(1,0,'s1'),(3,0,'s3_nonedge'),(3,1,'s3_edge')]:
        add(k,t,catalogue((7+k)//2,k,t),c['order7_'+key+'_factors'])
    for b in c['order7_s5_blocks']:
        add(5,b['type_mask'],b['flags'],b['factors'])
    @cache
    def gram(k,t,x,y):
        a=blocks[k,t]
        return sum(i*j for i,j in zip(a[x],a[y]))
    a=blocks[1,0]
    q=[[gram(1,0,x,y) for y in a] for x in a]
    print("1-root flag masks",list(a),"Gram numerator",q)
    parts=dict.fromkeys(('edge','s4','stationarity','s1','s3_0','s3_1','s5'),0)
    for p in permutations(range(7)):
        edge=restrict(h,7,p[:3])
        parts['edge']+=edge*m*m
        parts['stationarity']+=3*tau*edge*(restrict(h,7,p[3:6])-restrict(h,7,p[:1]+p[3:5]))
        for k in (1,3,4,5):
            t=restrict(h,7,p[:k])
            if (k,t) not in blocks: continue
            l=(7+k)//2
            x=canon(restrict(h,7,p[:l]),l,k)
            y=canon(restrict(h,7,p[:k]+p[l:2*l-k]),l,k)
            parts['s'+str(k)+('_'+str(t) if k==3 else '')]+=gram(k,t,x,y)
    print("Lex mask",h,parts)
    assert sum(parts.values())==179920412317534044
    print("coefficient",Fraction(sum(parts.values()),5040*m*m))
if __name__=='__main__':
    construction()
    audit()
