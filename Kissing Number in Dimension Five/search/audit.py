"""Certify a rational bracket for the best saved candidate after exact row normalization."""
from pathlib import Path
import json, itertools
from decimal import Decimal
from math import gcd, isqrt

root=Path(__file__).resolve().parent
def read(name):
    return json.loads((root/(name+'.json')).read_text(),parse_float=Decimal)

def integers(v):
    q=[Decimal(c).as_integer_ratio() for c in v]
    d=1
    for _,s in q:
        d=d*s//gcd(d,s)
    return [a*(d//b) for a,b in q]

def dot(x,y): return sum(a*b for a,b in zip(x,y))

def audit(record):
    X=[integers(v) for v in record['rows']]
    assert len(X)==41 and all(len(x)==5 and dot(x,x)>0 for x in X)
    m=10**12
    worst=over=0
    for x,y in itertools.combinations(X,2):
        t=dot(x,y)
        if t<=0: continue
        q=dot(x,x)*dot(y,y)
        over+=4*t*t>q
        worst=max(worst,isqrt(t*t*m*m//q))
    assert worst>m//2 and over>0
    return worst,over

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions.")
    best=None
    for name,rs in [(d['name'],d['final']) for d in read('insertions')]+[('contact',read('contacts')['final'])]:
        w,i,over=min((w,i,n) for i,r in enumerate(rs) for w,n in [audit(r)])
        print(f"{name} {w}/10^12 <= max < {w+1}/10^12, {over} pairs over 1/2, index {i}")
        if not best or w<best[0]:best=(w,name,i,over)
    print("Overall lowest lower endpoint, source, index, excess count",best)

