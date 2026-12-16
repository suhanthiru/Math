"""Small throughput and exact-accumulation test for optional CUDA search."""
from gpu import *
from cupy_backends.cuda.libs import cublas as blas
import numpy as np
def gemm(X,Y,out,k,off=0,algo=-1):
    # X, Y row-major int8. Compute X[:, :k] @ Y[:, off:off+k].T in column-major int32.
    one=np.array(1,np.int32);zero=np.array(0,np.int32)
    h=cp.cuda.device.get_cublas_handle()
    blas.gemmEx(h,blas.CUBLAS_OP_T,blas.CUBLAS_OP_N,
                   X.shape[0],Y.shape[0],k,one.ctypes.data,X.data.ptr,3,X.strides[0],
                   Y.data.ptr+off,3,Y.strides[0],zero.ctypes.data,out.data.ptr,10,
                   out.strides[1]//4,blas.CUBLAS_COMPUTE_32I,algo)

def run(n=4096,k=8192):
    x=np.random.default_rng(143).integers(-126,127,(n,k),dtype=np.int8)
    u=cp.asarray(x);out=cp.empty((n,n),dtype=cp.int32,order='F')
    for algo in [-1,99]:
        for d in [k//4,k]:
            gemm(u,u,out,d,k-d,algo)
            sync()
            nloops=8
            t=time.monotonic()
            for i in range(nloops):gemm(u,u,out,d,k-d,algo)
            sync()
            sec=(time.monotonic()-t)/nloops
            print('algo/n/k',algo,n,d,'sec',sec,'TOPS',n*n*d*2e-12/sec)
            assert np.array_equal(out[:16,:16].get(),x[:16,:d].astype(np.int32)@x[:16,k-d:].astype(np.int32).T)
if __name__=='__main__':run()
