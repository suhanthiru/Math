"""Experiment with legal output labels and terminal ball intersections."""
from encode import vertices,terms,pins,pairs
from pathlib import Path
import json,time,sys,math,itertools as it
from functools import lru_cache
import numpy as np

def size(side,grid=True):
    # each support of positive masses is specified by its minimal elements
    compatible=[sum(1<<j for j,(y,b) in enumerate(side) if j>i and x&y and x&~y and y&~x)
                for i,(x,a) in enumerate(side)]
    @lru_cache(None)
    def count(s):
        if not s:return 1
        i=(s&-s).bit_length()-1
        return count(s&(s-1))+(side[i][1] if grid else 1)*count(s&compatible[i])
    return count((1<<len(side))-1)

def costs(n,side,X):
    # d(x,p_t)=sum(x)+|p_t|-2 sum_{J contains t}x_J
    W=np.array([[1-2*((m>>i)&1) for i in range(n+1)] for m,_ in side],dtype=np.int32)
    p=np.array([sum(y) for y in pins(n,side)],dtype=np.int32)
    return np.asarray(X,dtype=np.int32)@W+p

def output_labels(R,limit=2000000):
    m=size(R)
    if m>limit:raise ValueError(f'large ({m} output labels)')
    dt=np.uint8 if max(a for _,a in R)<256 else np.int32
    y=np.empty((m,len(R)),dtype=dt)
    for i,row in enumerate(vertices(R,'unit')):y[i]=row
    assert i+1==m
    return y

def sets(n,R,Y):
    d=costs(n,R,Y)
    return [[int.from_bytes(np.packbits(col<=k,bitorder='little').tobytes(),'little')
            for k in range(int(col.max())+1)] for col in d.T]

def bits(a):
    while a:
        t=a&-a
        yield t.bit_length()-1
        a-=t

def candidates(n,L,X,M):
    for dx in costs(n,L,X).tolist():
        b=0
        for i,(d,col) in enumerate(zip(dx,M)):
            p=col[min(d,len(col)-1)]
            b=b&p if i else p
            if not b:break
        yield b

def inspect(rec,mode='real',limit=350000):
    t=time.monotonic()
    n,L,R=terms(rec['vector'])
    nl=size(L,mode=='unit')
    nr=size(R)
    if nr>limit or nl>500000:return {'out':nr,'in':nl,'status':'large'}
    X=list(vertices(L,mode))
    Y=output_labels(R,limit)
    M=sets(n,R,Y)
    C=np.fromiter((b.bit_count() for b in candidates(n,L,X,M)),dtype=np.int32)
    if C.min()==0:
        return dict(status='EMPTY',x=list(X[C.argmin()]),out=nr,i=int(C.argmin()))
    return dict(status='ok',points=len(X),out=nr,unique=int((C==1).sum()),small=int((C<=30).sum()),
                med=int(np.median(C)),max=int(C.max()),avg=round(float(C.mean()),2),sec=round(time.monotonic()-t,2))

def main():
    rows=json.loads(Path('records/nonunit.json').read_text())
    stats={}
    for r in sorted(rows,key=lambda r:size(terms(r['vector'])[2])):
        s=inspect(r)
        print(r['row'],s,flush=True)
        stats[r['row']]=s
        Path('tmp/labelstat.json').write_text(json.dumps(stats,indent=1))
if __name__=='__main__':main()
