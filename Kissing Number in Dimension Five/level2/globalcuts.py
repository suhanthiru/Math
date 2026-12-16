"""Products of Delsarte energies with nonnegative edge counts, fixed N.
Float64 experiments. A negative pivot gives a direction to investigate.
"""
from itertools import combinations
from pathlib import Path
import numpy as np
import sys, math
from model import Block
from condition import transform_matrix
from atoms import BASE
from multiplier import types
from localize import weight
from numpy.polynomial.chebyshev import chebvander

def gegen(X,d):
    # Normalized zonals in R^5, P_l(1)=1.
    yield np.ones_like(X)
    if d<1:return
    q,p=np.ones_like(X),X
    yield p
    for i in range(1,d):
        q,p=p,((2*i+3)*X*p-i*q)/(i+3)
        yield p
def conditional(P,N):
    # Condition on a marked edge. Its disjoint edge is column 5-i.
    m=N-2
    opp=P[:,::-1]
    return N+2*P+m*(P.sum(axis=1)[:,None]-P-opp)+m*(m-1)*opp
def column(X,w,N,L,d,start,levels=None):
    # w has mass binom(N,4). The natural reference size of V_l is N.
    V=[]
    bs=[];meta=[]
    for k,P in enumerate(gegen(X,L)):
        if not k or (levels is not None and k not in levels):continue
        for kind,s in types(d):
            if s<0:continue
            A=conditional(P,N)
            b=Block(('global',k,kind),list(range(s+1)),start)
            U=chebvander((4*X+1)/3,s)
            C=np.zeros((len(X),b.size))
            R=np.zeros((s+1,s+1))
            F=np.broadcast_to(weight(X,kind),X.shape)
            for j in range(6):
                T=U[:,j]
                R+=(T.T*(N*w*F[:,j]))@T
                C+=T[:,b.i]*T[:,b.j]*b.scale*(A[:,j]*F[:,j])[:,None]
            W=np.linalg.inv(np.linalg.cholesky(R))
            V.append(C@transform_matrix(b,W).T)
            meta.append(((k,kind),W))
            bs.append(b)
            start+=b.size
    return np.column_stack(V),bs,meta
def read(f,N=43):
    a=np.load(f)
    X=a['x4'];w=a['w'][-len(X):]
    return X,w*(math.comb(N,4)/w.sum())
def product(X,w,N,L):
    vals=np.array([p.ravel() for p in gegen(X,L)])
    norm=np.repeat(w,6)/(6*w.sum())
    # E[V_i V_j] computed using root factor V_i=N+N(N-1)P_i.
    fields=N*(1.+(N-1)*vals)
    V=N*(1.+(N-1)*(vals@norm))
    G=np.empty((L+1,L+1))
    for j in range(L+1):
        C=conditional(vals[j].reshape(-1,6),N).ravel()
        G[:,j]=fields@(C*norm)
    return V,G
def diag(f,N=43,L=22):
    X,w=read(f,N)
    print('source',f)
    M,T=product(X,w,N,L)
    assert np.allclose(T,T.T,rtol=1.e-9,atol=1.e-6)
    print('V',np.round(M,4))
    print('V products min',T.min(),np.unravel_index(T.argmin(),T.shape),'negative',sum(sum(T<0)))
    print('products matrix min eigenvalue',np.linalg.eigvalsh(T)[0])
    # All edge polynomials nonnegative through degree 2r+1.
    r=8
    Z=chebvander((4*X.ravel()+1)/3,r)
    for kind in [1,2]:
        g=weight(X.ravel(),kind)*np.repeat(w,6)
        M=Z.T@(g[:,None]*Z)
        W=np.linalg.inv(np.linalg.cholesky(M))
        R=Z@W.T
        worst=[]
        for k,P in enumerate(gegen(X,L)):
            if k==0:continue
            H=conditional(P,N).ravel()
            B=R.T@((g*H)[:,None]*R)
            for n in range(1,r+2):
                eig=np.linalg.eigvalsh(B[:n,:n])[0]
                if eig<-.00001:
                    worst.append((k,2*n-1,round(float(eig),5)))
                    break
        print('factor',kind,'first violations',worst,flush=True)
if __name__=='__main__':
    for f in sys.argv[1:]:diag(f)
