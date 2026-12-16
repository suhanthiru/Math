"""Dyadic integer-count cuts for the fixed-size four-point moment problem.

Given an ordered pair (i,j), its t-bin, a statistic of the two incident
angles, and a bin for that statistic, let D count selected remaining sites.
For k integral, (D-k)(D-k-1)>=0.  Averaging over each of 12 ordered pairs
inside a quadruple implements the fixed-N conditional expectation.
"""
import json
from itertools import combinations,permutations
from pathlib import Path
import numpy as np
from atoms import BASE

EDGES=list(combinations(range(4),2))
def edge(i,j):
    return EDGES.index(tuple(sorted((i,j))))
def triples():
    for i,j in permutations(range(4),2):
        a,b=(u for u in range(4) if u!=i and u!=j)
        yield (edge(i,j),edge(i,a),edge(j,a),edge(i,b),edge(j,b))
def leg(x,y,key):
    if key=='star':return x
    if key=='both':return np.minimum(x,y)
    if key=='either':return np.maximum(x,y)
    raise ValueError(key)
def components(X):
    a=np.array(list(triples()))
    return [X[:,h] for h in a.T]
def raw(V,N,row):
    key,k,L,H,lo,hi=row
    t,u,v,r,s=V
    a=leg(u,v,key);b=leg(r,s,key)
    g=(L/256<=t)&(t<H/256)
    x=(lo/256<=a)&(a<hi/256)
    y=(lo/256<=b)&(b<hi/256)
    m=N-2
    return np.sum(g*(m*(m-1)*(x&y)-k*m*(x.astype(np.int32)+y)+k*(k+1)),axis=1)
def columns(X,N,file,tot=None):
    rows=json.loads(Path(file).read_text(encoding='utf-8-sig'))
    V=components(X)
    Z=np.stack([raw(V,N,row) for row in rows],axis=1)
    if tot is None:return Z
    return Z/(12*(N-2)*tot)
def find(X,w,N=43,step=4):
    """One-dimensional minimum interval sums on the grid of t."""
    t,u,v,r,s=V=[h.ravel() for h in components(X)]
    m=N-2
    grid=np.r_[np.arange(-256,129,step),129]
    i=np.searchsorted(grid/256,t,side='right')-1
    wt=np.repeat(w,12)/(12*sum(w))
    def bins(f):return np.bincount(i,wt*f,minlength=len(grid)-1)
    W=bins(1.)
    K=np.arange(m)[:,None]
    tests=[]
    h=np.arange(-240,129,16)
    tight=[(-84,12),(-72,8),(-80,16),(-72,-16),(-128,8),(-84,32),(-156,-32),(-232,-160),(-232,-192),(-228,-220)]
    for key in ['star','both','either']:
        a=leg(u,v,key);b=leg(r,s,key)
        pairs=[(int(j),129) for j in h]+tight+[(j,129) for j in (120,124,126,127)]
        for lo,hi in pairs:
            x=(lo/256<=a)&(a<hi/256); y=(lo/256<=b)&(b<hi/256)
            e=bins(x.astype(float)+y);f=bins(x&y)
            z=m*(m-1)*f-m*K*e+K*(K+1)*W
            Q=np.column_stack([np.zeros(m),np.cumsum(z,axis=1)])
            val=np.minimum.accumulate(Q[:,::-1],axis=1)[:,::-1]-Q
            k,j=map(int,np.unravel_index(val.argmin(),val.shape))
            if val[k,j]>-1e-5:continue
            j2=j+int(Q[k,j:].argmin())
            row=(key,k,int(grid[j]),int(grid[j2]),lo,hi)
            tests.append((float(val[k,j]),row))
    return sorted(tests)
def main():
    import sys
    from counts import read_table
    out,n=sys.argv[1:3]
    best={}
    sources=[]
    for name in sys.argv[3:]:
        X,w=read_table(name)
        sources.append((X,w))
        tests=find(X,w)
        print(name,len(tests),'worst',tests[:3],flush=True)
        for val,row in tests:best[row]=min(best.get(row,0.),val)
    tests=sorted(best,key=best.get)
    if not tests:raise ValueError('no cuts found')
    tests=tests[:int(n)]
    Path(out).write_text(json.dumps(tests,indent=1)+'\n',encoding='ascii')
    values=[]
    for X,w in sources:
        q=w@columns(X,43,out)/(w.sum()*12)
        values.append(q)
        print('saved',len(q),'violations',sum(q<0),'min',q.min(),tests[q.argmin()])
    if any(min(abs(q[i]-best[u]) for q in values)>1.e-6 for i,u in enumerate(tests)):
        raise ArithmeticError('minimum inconsistent')
if __name__=='__main__':main()
