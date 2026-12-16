"""Small exact-code control for the two-root indicator expansion."""
from itertools import combinations
from pathlib import Path
import sys,json
import numpy as np
from math import comb
import flags
from model import BASE

def main(config):
    # Eleven points from a rotated D5 root shell, with antipodal pairs.
    E=np.eye(5)
    Y=np.array([(E[i]+s*E[j])*q for i,j in combinations(range(5),2)
              for s in (-1,1) for q in (-1,1)])[[0,1,2,3,4,7,9,13,19,27,37]]
    G=Y@Y.T/2;n=len(Y)
    S=np.array([[G[i,j] for i,j in combinations(u,2)] for u in combinations(range(n),4)])
    spec=json.loads(Path(config).read_bytes())
    cuts=flags.values(spec['cuts']);bands=flags.values(spec['bands'])
    h=(len(cuts)+1)**2
    m=len(cuts)+1
    r=np.random.default_rng(51931)
    H={}
    for b,k,o,ix in spec['blocks']:
        Z=np.zeros((h,h))
        raw=r.normal(size=(len(ix),len(ix)))
        Z[np.ix_(ix,ix)]=raw@raw.T
        H[b,k,o]=Z
    got=flags.dual(S,n,spec,H).sum()/(n-3)
    want=0
    for i,j in combinations(range(n),2):
        X=np.delete(np.arange(n),[i,j])
        xl=np.searchsorted(cuts,G[i,X],side='right')
        yl=np.searchsorted(cuts,G[j,X],side='right')
        t=G[i,j]
        band=np.searchsorted(bands,t,side='right')
        p=Y[i]+Y[j];q=Y[i]-Y[j]
        U=Y[X].copy()
        for V in (p,q):
            if V@V:U-=np.outer(U@V,V)/(V@V)
        A=(U@U.T)/2
        P=np.outer(np.diag(A),np.diag(A))
        d=4 if t==-1 else 3
        polys=[np.ones_like(A),A,(d*A**2-P)/(d-1),((d+2)*A**3-3*A*P)/(d-1)]
        for o in (0,1):
            a=np.minimum(xl,yl)*m+np.maximum(xl,yl)
            s=np.sign(yl-xl) if o else np.ones_like(xl)
            for k,L in enumerate(polys):
                w=H.get((band,k,o))
                if w is None:continue
                want+=np.sum(np.outer(s,s)*L*w[np.ix_(a,a)])
    print(config,'direct score',want,'difference',got-want,flush=True)
    if abs(got-want)>1.e-9*max(abs(want),1):raise ArithmeticError('direct sum mismatch')
    # Also compare the sparse solver coordinates with raw dual evaluation.
    d=np.load(BASE/'certificates'/'gl1420.npz')
    A=d['x4'];w=d['w']
    Z,B,L=flags.make(A,43,w,config,0)
    H={};vec=r.normal(size=Z.shape[1])
    for b in B:
        k=b.lam[1:]
        U=np.zeros((h,h))
        U[np.ix_(b.basis,b.basis)]=np.outer(L[k],L[k])*b.mat(vec)
        H[k]=U
    u=Z@vec;v=flags.dual(A,43,spec,H)
    err=np.max(abs(u-v)/(1+abs(v)))
    if err>1.e-10:raise ArithmeticError(err)
    print('PASS sparse mapping',Z.shape,Z.nnz,err)
if __name__=='__main__':
    for x in sys.argv[1:]:main(x)
