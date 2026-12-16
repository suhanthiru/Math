"""Search F7 lifts by tight terminal extensions. Exploratory tests."""
import numpy as np
from pathlib import Path
import sys, json, collections
from labels import output_labels, costs, size
from encode import pins, terms, masks, vector
from listsearch import getvec

def pairs(v,need=3):
    n,L,R=terms(v)
    X=output_labels(L)
    print('space',len(X),size(R),flush=True)
    if need:
        stars=[i for i,(m,a) in enumerate(L) if (m&1 and m.bit_count()==4)]
        lp=[i for i,(m,a) in enumerate(L) if (m&1 and m.bit_count()==3)]
        print(stars,lp,flush=True)
        X=X[((X[:,stars]==1).sum(axis=1)>=need)|((X[:,lp]==1).sum(axis=1)>=need)]
    Y=output_labels(R)
    tab=collections.defaultdict(list)
    for y,r in zip(Y,costs(n,R,Y)):
        tab[r.tobytes()].append(y.tolist())
    H=[]
    for x,r in zip(X,costs(n,L,X)):
        for y in tab.get(r.tobytes(),[]):
            H.append((x.tolist(),y))
    print(len(X),'left',len(H),'matched',flush=True)
    return H

def lv(v,x,y):
    n,L,R=terms(v)
    out={m:0 for m in masks(n+1)}
    for side,rem,sgn in [(L,x,1),(R,y,-1)]:
        for (m,a),b in zip(side,rem):
            out[m]+=sgn*(a-b)
            out[m|1<<n]+=sgn*b
    return list(out.values())

def fmt(v):
    def tm(s):return ' + '.join((str(a*s) if abs(a)>1 else '')+''.join('ABCDEFGHIJKLMN'[i] for i in range(n) if m>>i&1) for m,a in zip(masks(n),v) if a*s>0)
    n=len(v).bit_length()
    return tm(1)+' >= '+tm(-1)

if __name__=='__main__':
    v=getvec('F7','real')
    n,L,R=terms(v)
    for v,tag in [(v,'all'),([q*(m&1) for m,q in zip(masks(7),v)],'center')]:
        P=pairs(v)
        for x,y in P[:5]:
            w=lv(v,x,y)
            _,L1,R1=terms(w)
            print(x,y,'compatible',size(L1,False),'right',size(R1))
        Path(f'tmp/lift_{tag}.json').write_text(json.dumps(P))
        if not P:pairs(v,0)
