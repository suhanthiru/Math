"""LP search using star, two-bulk and archived tight-graph tests."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
from encode import masks, terms, vector
from pathlib import Path
from functools import lru_cache
import itertools as it, collections, math, json,sys, time
import numpy as np
def hipvec(tag):
    line=next(s for s in Path('sources/hip/certificates/inequalities.txt').read_text().splitlines() if s.startswith(tag+' ('))
    n=int(line.split('(N = ')[1].split(')')[0])
    return vector(n,line.split(': ')[1].strip())

@lru_cache(maxsize=10)
def M(n):
    return ((np.array(masks(n),np.int32)[:,None]>>np.arange(n+1))&1).astype(np.int16)

def weights(n,cap=2,total=16,amax=0):
    W=np.array(list(it.product(range(cap+1),repeat=n+1)),np.int16)
    S=W.sum(1)
    take=(S%2==0)&(S>0)&(S<=total)&(np.gcd.reduce(W,1)==1)&(S>=2*W.max(1))
    if amax:take&=((W==cap).sum(1)<=amax)
    return W[take]
def evalstar(n,W):
    a=W@M(n).T
    U=np.minimum(a,W.sum(1,dtype=np.int16)[:,None]-a)
    assert U.max()<127
    return U.astype(np.int8)
def graphstar(n,w):
    return dict(vertices=n+2,edges=[[i,n+1,int(v)] for i,v in enumerate(w) if v])
def starset(n,cap=2,total=16,amax=0):
    W=weights(n,cap,total,amax)
    return W,evalstar(n,W)
def graph2(n,p,q,h):
    return dict(vertices=n+3,edges=[[i,n+1+j,int(v)] for j,w in enumerate((p,q)) for i,v in enumerate(w) if v]+[[n+1,n+2,int(h)]])
def eval2(n,p,q,h):
    p,q,h=map(np.asarray,(p,q,h))
    a=p@M(n).T;b=q@M(n).T
    c=p.sum(1,dtype=np.int16)[:,None]-a
    d=q.sum(1,dtype=np.int16)[:,None]-b
    return np.minimum(np.minimum(a+b,c+d),np.minimum(a+d,c+b)+h[:,None]).astype(np.int8)

def rank(A):
    if not len(A):return 0
    G=np.zeros((A.shape[1],A.shape[1]))
    for i in range(0,len(A),4096):
        B=A[i:i+4096].astype(float);G+=B.T@B
    return np.linalg.matrix_rank(G,tol=1e-6)
def fastfilter(v,A):
    return A@np.asarray(v,dtype=np.int16)
def null(v):
    return [q if m&1 else 0 for m,q in zip(masks(len(v).bit_length()),v)]
def main():
    tags=sys.argv[2:] or ['F7','E0','Q8','Q8\'','Q8\'\'']
    for n in (7,8):
        S={tag:hipvec(tag) for tag in tags}
        Q={tag:v for tag,v in S.items() if len(v).bit_length()==n}
        if not Q:continue
        t=time.monotonic()
        W,A=starset(n,int(sys.argv[1]),14)
        print(n,len(W),'stars', round(time.monotonic()-t,2),flush=True)
        for tag,v in Q.items():
            D=fastfilter(v,A)
            tight=A[D==0]
            print(tag,'min',D.min(),'tight',len(tight),'rank',rank(tight),'seconds',round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':main()
