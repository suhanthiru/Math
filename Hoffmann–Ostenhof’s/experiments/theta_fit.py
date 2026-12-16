"""Search for a strict separator for the theta LP without a simplex run."""
from theta import generate
from pathlib import Path
import numpy as np
import scipy.sparse as sp
import scipy.optimize as so
import sys

def run(size,iters):
    key='tmp/theta'+''.join(map(str,size))
    A,idx,_=generate(size)
    print(size,A.shape,A.nnz,flush=True)
    c=np.array(A.power(2).sum(axis=0)).ravel().astype(float)
    scale=1/np.maximum(c,1)**.5
    B=(A@sp.diags(scale)).tocsr()
    n=[0]
    def fun(y):
        u=np.maximum(1-B@y,0)
        z=-B.T@u
        n[0]+=1
        if n[0] in (1,10,30,100,300,600,1000) or n[0]%2000==0:
            print(n[0],u@u,u.max(),np.abs(z).max(),np.count_nonzero(u),flush=True)
        return u@u*.5,z
    e=so.minimize(fun,np.zeros(A.shape[1]),method='L-BFGS-B',jac=True,options={'gtol':1e-10,'ftol':1.e-16,'maxiter':iters,'maxcor':20})
    v=scale*e.x
    u=np.maximum(1-A@v,0)
    print(e.message,e.fun,u.max(),abs(A.T@u).max(),flush=True)
    np.save(key+'_res',u)
    if u.max()>=1:return
    mul=1
    while min(A@np.rint(v*mul))<=0:mul*=2
    a=np.rint(v*mul).astype('int64')
    assert min(A@a)>0
    out=['%d %d %s %d'%(i,j,','.join(''.join(map(str,d)) for d in D),a[k])
         for (i,j,D),k in idx.items() if a[k]]
    print(len(out),abs(a).max(),min(A@a),flush=True)
    Path(key+'_fit.txt').write_text('\n'.join(out))
if __name__=='__main__':run(tuple(map(int,sys.argv[1:4])),int(sys.argv[4]))
