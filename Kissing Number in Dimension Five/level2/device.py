"""Optional binary64 CUDA backend, no role in exact verification."""
from gpu import cp, sync, memory
import numpy as np
from cupy_backends.cuda.libs import cublas as blas
import time
def syrk(X,H,beta):
    # X is row major, so cuBLAS sees X^t. H is column major.
    handle=cp.cuda.device.get_cublas_handle()
    one=np.array(1.,dtype='d')
    beta=np.array(beta,dtype='d')
    k,n=X.shape
    assert X.flags.c_contiguous and H.flags.f_contiguous and H.dtype==X.dtype==np.float64
    blas.dsyrk(handle,blas.CUBLAS_FILL_MODE_LOWER,blas.CUBLAS_OP_N,
               n,k,one.ctypes.data,X.data.ptr,n,beta.ctypes.data,H.data.ptr,n)

class CuRows:
    def __init__(self,A,chunk=6144):
        self.m,self.n=A.shape
        self.chunk=chunk
        self.slices=[slice(i,min(self.m,i+chunk)) for i in range(0,self.m,chunk)]
        self.A=cp.asarray(A)
        self.H=cp.empty((self.n,self.n),'d',order='F')
        self.buf=cp.empty((min(chunk,self.m),self.n),'d')
        sync()
        memory()
    def right(self,r):
        return (self.A@cp.asarray(r)).get()
    def left(self,l):
        return (cp.asarray(l)@self.A).get()
    def hess(self,D):
        v=cp.sqrt(cp.asarray(D))
        for i,sl in enumerate(self.slices):
            X=self.buf[:sl.stop-sl.start]
            cp.multiply(v[sl,None],self.A[sl],out=X)
            syrk(X,self.H,float(i>0))
        return self.H.get(order='F')

if __name__=='__main__':
    import sys
    rng=np.random.default_rng(943)
    m,n=map(int,sys.argv[1:3])
    A=rng.normal(size=(m,n))
    D=rng.uniform(.1,1,m)
    G=CuRows(A,int(sys.argv[3]) if len(sys.argv)>3 else 2304)
    t=time.monotonic()
    H=G.hess(D)
    elapsed=time.monotonic()-t
    print('H',m,n,elapsed,m*n*n/elapsed/1e9,'GF/s')
    for i in rng.integers(0,n,5):
        q=(A[:,i]*D)@A
        print('column',i,'error', abs(q-np.r_[H[i,:i],H[i:,i]]).max())
