"""Pick small folded domains for sufficient positive search."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from math import prod
import json,sys
from encode import terms,masks
def projection(q,d):
    n=len(q).bit_length()
    Ts=[i for i in range(n+1) if i!=d];u=Ts.pop()
    tot={z:0 for z in masks(n-1)}
    for i,x in zip(masks(n),q):
        j=sum(1<<t for t,b in enumerate(Ts) if i>>b&1)
        if i>>u&1:j^=(1<<(n-1))-1
        if j:tot[j]+=x
    return list(tot.values())
def plan(q):
    n,L,R=terms(q)
    crosses=[]
    for s,a in L:
        crosses.append(sum(1<<i for i,(t,b) in enumerate(L) if s&t and s&~t and t&~s))
    @lru_cache(None)
    def value(x,b):
        if not x:return 1
        i=x.bit_length()-1
        return value(x^(1<<i),b)+L[i][1]//b*value(x&crosses[i],b)
    def val(st):
        return prod(value(sum(1<<j for j,h in enumerate(st) if h==b),b) for b in set(st))
    s=tuple(a for m,a in L)
    print('original',val(s),'all',val((1,)*len(s)))
    opts=product(*[[k for k in range(1,a+1) if a%k==0] for m,a in L])
    out=sorted((val(st),st) for st in opts)
    for v,st in out[:10]:
        print(v,[(''.join(chr(i+65) for i in range(n) if m>>i&1),h) for (m,a),h in zip(L,st) if a!=h])
    return out
if __name__=='__main__':
    q=json.loads(Path('records/T8.json').read_text())
    plan(q);plan(projection(q,1))
