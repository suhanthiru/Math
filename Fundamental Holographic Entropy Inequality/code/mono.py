"""Test the A-O interval in isolation, without arc or output-folding assumptions."""
import itertools as it
from math import prod
from pathlib import Path
import json,time
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

LEFT=('BC','DE','FG','BDF','BEG','CDG','CEF')
RIGHT=('B','D','F','BDG','BEF','CDF','CEG','BCDEFG')
BETA=(2,2,2,1,1,1,3,2)
OTHER='BCDEFG'

def limits(X,Y,left=LEFT,right=RIGHT):
    a=np.array([[int(t in m) for t in OTHER] for m in left],dtype=np.int16)
    b=np.array([[int(t in m) for t in OTHER] for m in right],dtype=np.int16)
    cx=np.array(X,dtype=np.int16)@a
    cy=np.array(Y,dtype=np.int16)@b
    iy=[np.flatnonzero(np.array(Y).sum(axis=1)==k) for k in range(15)]
    result={}
    for x,c in zip(X,cx):
        subset=iy[sum(x)]
        result[x]=[tuple(Y[t]) for t in subset[np.all(cy[subset]>=c,axis=1)]]
    return result

def unary(split):
    axes=[(0,1,2) if i in split else (0,2) for i in range(7)]
    return list(it.product(*axes)),[1 if i in split else 2 for i in range(7)]

def mask(y):
    z=0
    for r,w in zip(y,BETA):
        z=z<<w | (1<<r)-1
    return z

def sat(X,C,d,core=False,export=None):
    with Solver(name='cadical195') as s:
        xs={x:i+1 for i,x in enumerate(X)}
        k=len(xs)
        rows={}
        for x in X:
            k0=k+1
            k+=len(C[x])
            ids=list(range(k0,k+1))
            rows[x]=list(zip([mask(y) for y in C[x]],ids))
            s.add_clause([-xs[x]]+ids if core else ids)
            if len(ids)>1:
                enc=CardEnc.atmost(lits=ids,bound=1,encoding=EncType.seqcounter,top_id=k)
                s.append_formula(enc.clauses);k=enc.nv
        for x in X:
            for i in range(7):
                if x[i]==0:continue
                u=x[:i]+(x[i]-d[i],)+x[i+1:]
                for z,a in rows[x]:
                    out=[b for w,b in rows[u] if not w&~z]
                    if len(out)!=len(rows[u]):s.add_clause(([-xs[u]] if core else [])+[-a]+out)
        ok=s.solve(assumptions=list(xs.values()) if core else [])
        if not ok and core:return [X[p-1] for p in s.get_core()]
        if ok and export is not None:
            model=set(s.get_model())
            export.extend([list(C[x][next(i for i,(_,a) in enumerate(rows[x]) if a in model)]) for x in X])
        return ok

def go():
    t=time.monotonic()
    X,d=unary(range(7))
    Y=list(it.product(*(range(b+1) for b in BETA)))
    C=limits(X,Y)
    print('raw labels',sum(map(len,C.values())),max(map(len,C.values())),flush=True)
    res=sat(X,C,d,True)
    print('all',len(res) if isinstance(res,list) else res,time.monotonic()-t,flush=True)
    if isinstance(res,list):Path('tmp/mono_core.json').write_text(json.dumps(res))
    else:return
    for k in range(1,8):
        fails=[]
        for split in it.combinations(range(7),k):
            X,d=unary(split)
            ok=sat(X,C,d)
            if not ok:fails.append(split)
        print('split',k,fails,'time',time.monotonic()-t,flush=True)
        if fails:
            X,d=unary(fails[0])
            res=sat(X,C,d,True)
            Path('tmp/min_split.json').write_text(json.dumps(dict(splits=fails,core=res)))
            break
if __name__=='__main__':go()
