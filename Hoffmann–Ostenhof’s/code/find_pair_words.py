"""Find integer pair scores. Discovery only, verification uses pair_words.py."""
from pair_words import *
import sys
from array import array
import scipy.optimize as so
import scipy.sparse as sp
import numpy as np

def search(n,limit=5000):
    J=array('i');V=array('b');I=array('i',[0])
    ix={}
    for w,_ in cycles(n):
        A=positions(w)
        if any(len(q) in (1,2) for q in A):continue
        for key,b in signals(w,A):
            J.append(ix.setdefault(key,len(ix)));V.append(b)
        I.append(len(J))
    A=sp.csr_matrix((np.asarray(V,dtype='float64'),np.asarray(J),np.asarray(I)),
                    shape=(len(I)-1,len(ix)))
    del J,V,I
    A.sum_duplicates();A.eliminate_zeros()
    B=A.tocsc()
    r=np.sqrt(np.maximum(1,np.asarray(B.power(2).sum(axis=0)).ravel()))
    B.data/=np.repeat(r,np.diff(B.indptr))
    # Use the scaled matrix in row order for both products.
    B=B.tocsr()
    if not np.all(np.isfinite(B.data)):raise ValueError('matrix')
    print(n,A.shape,A.nnz,flush=True)
    count=0
    def hinge(y):
        nonlocal count
        count+=1
        z=np.maximum(0,1-B@y)
        v=z@z
        if count in (1,10,25,50,100) or count%200==0:
            print(n,count,v,z.max(),np.count_nonzero(z),flush=True)
        return v/2,-(B.T@z)
    sol=so.minimize(hinge,np.zeros(len(ix)),method='L-BFGS-B',jac=True,
        options={'maxiter':limit,'gtol':1e-12,'ftol':1e-16,'maxcor':14})
    print(n,count,sol.fun,sol.message,flush=True)
    for j in range(28):
        z=np.rint((sol.x/r)*2**j).astype('int64')
        if (A@z).min()>=1:
            raw=''.join(f'{m} {d} {int(u)}\n' for (m,d),u in zip(ix,z) if u)
            path(n).write_bytes(gzip.compress(raw.encode('ascii'),mtime=0))
            print('written',n,j,np.abs(z).max(),np.count_nonzero(z),flush=True)
            return
    print('no certificate',n,flush=True)

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):search(n)
