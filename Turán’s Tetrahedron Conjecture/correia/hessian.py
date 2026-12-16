"""Numerical pricing: six-root conditional Hessian cuts. No proof uses these floats."""
from itertools import combinations,permutations
from functools import lru_cache
from math import comb
from pathlib import Path
import json
import numpy as np

V=tuple(range(7))
B=tuple(sorted(combinations(range(6),3),key=lambda e:e[::-1]))
E=tuple(sorted(combinations(range(6),2),key=lambda e:e[::-1]))
P=list(permutations(range(6)))
R=[tuple(i for i in V if i!=v) for v in V]
def bit(i,j,k):
    a,b,c=sorted([i,j,k])
    return a+comb(b,2)+comb(c,3)
def pick(h,bits):
    return sum(((h>>j)&1)<<i for i,j in enumerate(bits))
def deleted(h,v):
    r=R[v]
    return pick(h,[bit(r[i],r[j],r[k]) for i,j,k in B]),pick(h,[bit(r[i],r[j],v) for i,j in E])
M=np.array([[bit(p[i],p[j],p[k]) for i,j,k in B] for p in P],dtype=np.int32)
Y=np.array([[E.index(tuple(sorted((p[i],p[j])))) for i,j in E] for p in P],dtype=np.int32)
def maps(bits):
    return [
            sum((((np.arange(1<<min(10,bits.shape[1]-i),dtype=np.int32)[None,:]>>j)&1)<<bits[:,i+j,None])
                for j in range(min(10,bits.shape[1]-i))) for i in range(0,bits.shape[1],10)]
def lookup(table,x):
    a,b=table
    return a[:,x&1023]|b[:,x>>10]
# From a mask J to relabelled masks p(J). Find p taking J to its minimum.
TABLE=maps(M)
LNK=maps(Y)
@lru_cache(None)
def canonical(j):
    orbit=lookup(TABLE,j)
    key=orbit.min()
    return int(key),np.flatnonzero(orbit==key)
def price(dual,ref=.55730):
    agg={}
    mass={}
    pairs=np.arange(15)
    for h,y in dual:
        for v in V:
            j,x=deleted(int(h),v)
            typ,iso=canonical(j)
            links=lookup(LNK,x)[iso]
            agg.setdefault(typ,np.zeros(15))[:] += float(y)/7*((links[:,None]>>pairs)&1).mean(axis=0)
            mass[typ]=mass.get(typ,0.)+float(y)/7
    out=[]
    ones=np.ones((6,6))/6
    proj=np.eye(6)-ones
    for j,u in agg.items():
        g=np.zeros((6,6))
        for (a,b),c in zip(E,u): g[a,b]=g[b,a]=c
        for restrict,H in ((0,ref*mass[j]-g),(1,-proj@g@proj)):
            vals,bases=np.linalg.eigh(H)
            for val,z in zip(vals,bases.T):
                if val>=-1e-10: continue
                z=np.rint(z*1000).astype(int)
                if restrict: z[np.argmax(abs(z))]-=z.sum()
                out.append((float(val),int(j),int(restrict),float(mass[j]),z.tolist()))
    return sorted(out)
if __name__=="__main__":
    import sys
    dual=np.loadtxt(sys.argv[1])
    out=price(dual)
    print("dual",len(dual),"mass",dual[:,1].sum(),"negative",len(out),"restricted",sum(r[2] for r in out))
    for row in out[:10]: print(row)
    Path("hessian.json").write_text(json.dumps(out,indent=1))
