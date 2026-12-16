import sys,math
import numpy as np
from energyexact import points
from globalcuts import product,gegen
from itertools import combinations,product as cart

def test(path,L):
    n,X,w=points(path)
    if n:
        v,g=product(X[-1],w,n,L)
    else:
        # singleton contributes one on every entry
        q=len(X[0])
        g=np.full((L+1,L+1),w[0])
        v=np.full(L+1,w[0])
        for k in range(2,5):
            Y=X[k-1];s=w[q:q+len(Y)];q+=len(Y)
            edges=list(combinations(range(k),2))
            Z=np.array(list(gegen(Y,L)))
            if k==2:
                v+=2*Z[:,:,0]@s
                g+=2*s.sum()
            if k<=3:
                f=(4 if k==2 else 2)*(Z.sum(2)@s)
                g+=f[None,:]+f[:,None]
            for a,j in enumerate(edges):
                for b,r in enumerate(edges):
                    if len(set(j+r))==k:g+=4*(Z[:,:,a]*s)@Z[:,:,b].T
    assert np.max(np.abs(g-g.T))<1.e-5
    print('file',path,'V',np.round(v[:9],4),'negative offdiag',np.sum(g<0))
    u=sorted((i+j,i,j,round(float(g[i,j]),6)) for i in range(1,L+1) for j in range(i,L+1) if g[i,j]<0.)
    print('negatives',u[:14])
    R=np.zeros((L,L))
    for i in range(1,L+1):
        for j in range(1,L+1):
            R[i-1,j-1]=g[i,j]/np.sqrt(max(1e-10,g[i,i]*g[j,j]))
    print('normalized submatrix',np.round(R[:5,:5],5),flush=True)
for path in sys.argv[1:]:test(path,23)
