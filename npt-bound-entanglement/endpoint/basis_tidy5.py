"""Smaller integral bases for the active symmetric tensors."""
from spin_basis5 import *
from scipy.sparse.csgraph import connected_components
def tidy(Y):
    if not Y.size:return Y
    U=sp.csr_matrix(Y!=0)
    d,L=connected_components(U.T@U,directed=False)
    H=np.zeros_like(Y)
    for g in range(d):
        j=np.flatnonzero(L==g)
        if len(j)==1:
            H[:,j]=Y[:,j];continue
        i=np.flatnonzero(np.any(Y[:,j],axis=1))
        R=Y[np.ix_(i,j)]
        B,h,a=ZMat(R.T.tolist()).rref()
        assert a==len(j)
        if int(h).bit_length()<35:
            Z=np.array(B.tolist(),dtype='i8').T
        else:Z=np.array(B.tolist(),dtype=object).T
        V=colred(Z)
        assert maxint(V)<2**62
        H[np.ix_(i,j)]=V
    return H
def tag(L,p):
    v=''.join(str(x[1]) for x in L)
    return folder/('raw%d_%s.npy'%(p,v))
def test(p=2,k=4):
    t=perf_counter()
    folder.mkdir(parents=True,exist_ok=True)
    B=model(2,5)
    for l in reversed(list(combinations_with_replacement(B.L,k))):
        for h in reversed(B.L):
            L=l+(h,)
            Y=active(L,p)
            u=perf_counter()
            X=tidy(Y)
            print(p,k,'labels',tuple(a[1] for a in L),'size',X.shape,'nonzero',np.count_nonzero(Y),np.count_nonzero(X),'max',maxint(Y),maxint(X),'sec',round(perf_counter()-u,3),'total',round(perf_counter()-t,2),flush=True)
            np.save(tag(L,p),X)
def build():
    for p in (2,3,4,5):
        for k in (4,3,2,1):test(p,k)
if __name__=='__main__':build()
