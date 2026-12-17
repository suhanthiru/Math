"""Can a flexible alternating two-leg polynomial replace h0 for a
fixed four-site kernel? Search with exact dyadic grid rows. All
LPs in this file are numerical; a certificate needs a separate replay.
"""
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
import scipy.linalg as la
from pathlib import Path
import sys,json
E=list(combinations(range(4),2))
def ix(i,j):return E.index(tuple(sorted((i,j))))
def rules(d,mode):
    terms=[(i,l-i) for l in range(1,d) for i in range(l//2+1,l+1)]
    if 'scalar' in mode:terms=terms[:1]
    if 'add' in mode:terms=[p for p in terms if not p[1]]
    result=[]
    for l,f in enumerate(terms):
        for g in terms[l:]:
            room=d-sum(f)-sum(g)
            if 'gram' not in mode and 'frame' not in mode and 'root' in mode and f!=g:continue
            for a in range(room+1):
                for b in range(1 if 'gram' not in mode else room-a+1):
                    result.append((f,g,a,b))
    return result
def columns(X,d,mode):
    terms=rules(d,mode)
    V=np.polynomial.chebyshev.chebvander((4*X+1)/3,d)
    out=np.zeros((len(X),len(terms)))
    def leg(i,j,m):
        a=V[:,ix(i,m),:];b=V[:,ix(j,m),:]
        return {(p,q):a[:,p]*b[:,q]-b[:,p]*a[:,q] for p,q in set(h for f in terms for h in f[:2])}
    for i,j in E:
        m,n=sorted(set(range(4))-{i,j})
        A=leg(i,j,m);B=leg(i,j,n)
        U=V[:,ix(i,j)];W=V[:,ix(m,n)]
        for k,(f,g,a,b) in enumerate(terms):
            out[:,k]+=(A[f]*B[g]+A[g]*B[f])*U[:,a]*W[:,b]
    return out
def search(file,d,mode,out='',count=0):
    Z=np.load(file)
    X=Z['x4'];v=Z['y4']*1.e6
    if count:
        I=np.argsort(-v)[:count]
        X=X[I];v=v[I]
    T=columns(X,d,mode)
    print('variables',d,mode,T.shape,'maximum',v.max(),flush=True)
    S=np.unique(np.linspace(0,len(T)-1,min(len(T),max(2000,10*T.shape[1]))).astype(int))
    scale=la.norm(T,axis=0);scale[scale==0]=1
    T/=scale
    Q,R,p=la.qr(T[S],mode='economic',pivoting=True)
    rk=np.sum(np.abs(R.diagonal())>1.e-9)
    print('degree',d,'mode',mode,'rank',rk,flush=True)
    B=T[:,p[:rk]]
    H=np.column_stack((B*100.,np.ones(len(B))))
    # Row generation in the primal (coefficient) variables.
    I=np.arange(len(B)) if len(B)<5000 else np.unique(np.r_[np.argsort(-v)[:650],S])
    for step in range(25):
        r=linprog(-np.eye(1,rk+1,rk).ravel(),A_ub=H[I],b_ub=-v[I],
                  bounds=(-1.e3,1.e3),method='highs-ds',options={'primal_feasibility_tolerance':1.e-8,'dual_feasibility_tolerance':1.e-9})
        if r.x is None:print('error',r.message);return
        resid=v+H@r.x
        P=np.flatnonzero(resid>1.e-6)
        print(step,'points',len(I),'maximin',r.fun,'miss',len(P),'error',max(resid),'max coeff',max(abs(r.x)),flush=True)
        if r.fun>1.e-6 and max(abs(r.x))<999.9:
            w=-r.ineqlin.marginals
            print('SUPPORT',sum(w>0),'weights',w.sum(),'error',max(abs(T[I].T@w)),'mean',v[I]@w,flush=True)
            if out:
                Y=X[I[w>0]]
                Path(out).write_text(json.dumps(dict(data=Y.tolist(),deg=d,mode=mode),separators=(',',':')),encoding='ascii')
            return
        if not len(P):return
        I=np.unique(np.r_[I,np.argsort(-resid)[:min(len(P),1000)]])
if __name__=='__main__':search(sys.argv[1],int(sys.argv[2]),*sys.argv[3:5],*map(int,sys.argv[5:]))
