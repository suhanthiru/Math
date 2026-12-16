"""Optional 40-bit CPU row representation for numerical search only."""
import ctypes as c
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from atoms import BASE
from gpu import cp

unpack=cp.RawKernel(r'''
extern "C" __global__ void unpack(double* out,const unsigned int* hi,const unsigned char* lo,int n) {
    int k=blockIdx.x*256+threadIdx.x;
    if(k<n) {
        unsigned long long q=((unsigned long long)hi[k]<<32)|((unsigned long long)lo[k]<<24);
        out[k]=__longlong_as_double(q);
    }
}
''','unpack')
class Slim:
    __array_priority__=10000
    def __init__(self,shape,threads):
        self.m,self.n=shape
        self.shape=shape
        self.hi=np.empty(shape,dtype=np.uint32)
        self.lo=np.empty(shape,dtype=np.uint8)
        self.nbytes=self.hi.nbytes+self.lo.nbytes
        self.lib=c.CDLL(str(BASE/'scratch'/'slim.dll'))
        self.lib.compress.argtypes=[c.c_size_t]+[c.c_void_p]*3
        self.lib.compress.restype=None
        self.lib.product.argtypes=[c.c_size_t]*3+[c.c_void_p]*4
        self.lib.product.restype=None
        self.pool=ThreadPoolExecutor(threads)
        self.part=np.linspace(0,self.m,threads+1,dtype=int)
    def __setitem__(self,s,X):
        H=self.hi[s];L=self.lo[s]
        assert X.shape==H.shape and X.flags.c_contiguous and H.flags.c_contiguous and X.dtype==np.float64
        self.lib.compress(X.size,X.ctypes.data,H.ctypes.data,L.ctypes.data)
    def decompress(self):
        return ((self.hi.astype(np.uint64)<<32)|(self.lo.astype(np.uint64)<<24)).view(np.float64)
    def put_on_device(self,s,panel,scratch):
        # Scratch is the tensor buffer, reused only after reconstruction is done.
        H=self.hi[s];L=self.lo[s]
        n=H.size
        assert H.flags.c_contiguous and n==panel.size and n*5<=scratch.nbytes and panel.flags.c_contiguous
        assert panel.dtype==np.float64 and scratch.flags.c_contiguous and n<2**31
        q=scratch.data.ptr
        cp.cuda.runtime.memcpy(q,H.ctypes.data,4*n,cp.cuda.runtime.memcpyHostToDevice)
        cp.cuda.runtime.memcpy(q+4*n,L.ctypes.data,n,cp.cuda.runtime.memcpyHostToDevice)
        unpack(((n+255)//256,),(256,),(panel,scratch,scratch.ravel()[4*n:],np.int32(n)))
    def mv(self,x,transpose):
        assert x.shape==(self.m if transpose else self.n,)
        x=np.ascontiguousarray(x,dtype=np.float64)
        def part(s,e):
            y=np.empty(self.n if transpose else e-s)
            a=x[s:e] if transpose else x
            self.lib.product(e-s,self.n,int(transpose),self.hi[s:e].ctypes.data,
                             self.lo[s:e].ctypes.data,a.ctypes.data,y.ctypes.data)
            return y
        r=list(self.pool.map(part,self.part[:-1],self.part[1:]))
        return np.sum(r,axis=0) if transpose else np.concatenate(r)
    def __matmul__(self,x):return self.mv(x,False)
    def __rmatmul__(self,x):return self.mv(x,True)
