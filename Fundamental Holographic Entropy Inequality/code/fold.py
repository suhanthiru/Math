"""Construct sufficient smaller full-cube extension domains."""
import numpy as np
from listsearch import getvec,terms
from labels import size
import sys,itertools as it,time
from pathlib import Path

def grid_id(X,L):
    # mixed-radix code
    k=np.ones(len(L),dtype=np.uint64)
    for i in range(1,len(L)):k[i]=k[i-1]*(L[i-1][1]+1)
    return X@k

def fold(L,n=None,order=0):
    k=len(L)
    t=np.arange(1<<k,dtype=np.uint32) if n is None else n
    b=np.array([a for m,a in L],dtype=np.uint8)
    z=((t[:,None]>>np.arange(k,dtype=np.uint32))&1).astype(np.uint8)*b
    # two-source interaction gates, each an integral contraction fixing pins
    disjoint=[(i,j) for i,(m,a) in enumerate(L) for j,(w,c) in enumerate(L) if i<j and not m&w]
    nested=[(i,j) for i,(m,a) in enumerate(L) for j,(w,c) in enumerate(L) if i!=j and m&w==m]
    if order:
        rng=np.random.default_rng(order)
        rng.shuffle(disjoint);rng.shuffle(nested)
    for i,j in disjoint:
        d=np.minimum(z[:,i],z[:,j]);z[:,i]-=d;z[:,j]-=d
    for _ in range(k):
        done=True
        for i,j in nested:
            d=np.minimum(z[:,i],b[j]-z[:,j]);z[:,i]-=d;z[:,j]+=d
            if np.any(d):done=False
        if done:break
    else:raise ValueError('too many passes')
    return z

def quotient(L,order=0):
    Z=fold(L,order=order)
    ids=grid_id(Z,L)
    u,i,j=np.unique(ids,return_index=True,return_inverse=True)
    V=Z[i,:]
    return V,j.astype(np.int32)

if __name__=='__main__':
    for row in sys.argv[1:]:
        n,L,R=terms(getvec(row,'real'))
        V,j=quotient(L)
        print(row,len(V),len(j),size(L),[len(np.unique(col)) for col in V.T],flush=True)
