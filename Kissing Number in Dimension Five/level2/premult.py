"""Batched numerical congruences for panel assembly, using the empty Hessian as scratch."""
import numpy as np
from gpu import cp
src=r'''
extern "C" __global__ void project(double* Y, const double* allL, const int* tables, int width) {
    extern __shared__ double sm[];
    int block=blockIdx.y;
    int size=tables[3*block];
    int base=tables[3*block+1];
    const double* L=allL+tables[3*block+2];
    double* X=Y+blockIdx.x*width+base;
    int nn=size*size;
    double* tmp=sm+nn;
    for(int k=threadIdx.x;k<nn;k+=blockDim.x){
        int i=k/size,j=k-i*size;
        int a=min(i,j),b=max(i,j);
        int ix=a*size-a*(a+1)/2+b;
        sm[k]=X[ix]*(i==j?1.:0.7071067811865475244);
    }
    __syncthreads();
    for(int k=threadIdx.x;k<nn;k+=blockDim.x){
        int i=k/size,j=k-i*size;
        double t=0;
        for(int q=0;q<size;q++) t+=L[i*size+q]*sm[q*size+j];
        tmp[k]=t;
    }
    __syncthreads();
    for(int k=threadIdx.x;k<nn;k+=blockDim.x){
        int i=k/size,j=k-i*size;
        if(j>=i){
            int ix=i*size-i*(i+1)/2+j;
            double t=0;
            for(int q=0;q<size;q++) t+=tmp[i*size+q]*L[j*size+q];
            X[ix]=t*(i==j?1.:1.4142135623730950488);
        }
    }
}
'''
project=cp.RawKernel(src,'project')
class Congruence:
    def __init__(self,K,L,storage):
        desc=[]
        offset=0
        for b,W in zip(K.blocks,L):
            assert W.shape==(b.dim,b.dim)
            desc.append((b.dim,b.pos,offset))
            offset+=W.size
        self.desc=cp.asarray(np.array(desc,dtype=np.int32))
        self.L=cp.asarray(np.concatenate([W.ravel() for W in L]))
        self.ws=storage.H.ravel(order='F')
        self.shared=max(W.size for W in L)*16
        self.n=K.n
        if self.shared>48*1024:project.max_dynamic_shared_size_bytes=self.shared
    def __call__(self,Z,target):
        assert Z.dtype==np.float64 and Z.flags.c_contiguous and Z.size<=self.ws.size
        R=self.ws[:Z.size].reshape(Z.shape)
        cp.cuda.runtime.memcpy(R.data.ptr,Z.ctypes.data,Z.nbytes,cp.cuda.runtime.memcpyHostToDevice)
        project((len(Z),len(self.desc)),(256,),(R,self.L,self.desc,np.int32(self.n)),shared_mem=self.shared)
        if target.shape==Z.shape and target.flags.c_contiguous:
            cp.cuda.runtime.memcpy(target.ctypes.data,R.data.ptr,Z.nbytes,cp.cuda.runtime.memcpyDeviceToHost)
        else:
            # The auxiliary columns have their own storage.
            cp.cuda.runtime.memcpy(Z.ctypes.data,R.data.ptr,Z.nbytes,cp.cuda.runtime.memcpyDeviceToHost)
            target[:,:self.n]=Z
def check():
    from condition import Kernel,transform_matrix
    import types
    r=np.random.default_rng(2334)
    for d1,d2 in [(8,10),(14,24),(14,26)]:
        K=Kernel(d1,d2)
        L=[r.normal(size=(b.dim,b.dim)) for b in K.blocks]
        Z=r.normal(size=(19,K.n))
        out=np.empty((len(Z),K.n+5))
        C=Congruence(K,L,types.SimpleNamespace(H=cp.empty(Z.size)))
        C(Z.copy(),out)
        diff=[]
        for b,q in zip(K.blocks,L):
            # Compare against direct dense matrix products, including diagonal scalings.
            for i in range(len(Z)):
                v=b.mat(out[i]);u=q@b.mat(Z[i])@q.T
                diff.append(abs(v-u).max())
        print('congruence',d1,d2,'largest discrepancy',max(diff))
        assert max(diff)<1.e-10
if __name__=='__main__':check()
