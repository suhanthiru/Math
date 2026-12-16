"""Device Hessians with hybrid blocked Cholesky for the sampled solver.
All arithmetic here is exploratory. The exact checker is a separate CPU program.
"""
from device import *
from ipm import Equations, Scaling, Cone, Rows
from condition import transform_matrix
import scipy.linalg as la
from atoms import BASE

def cholesky(A,block=512,subtract=None):
    n=len(A)
    assert A.shape==(n,n) and A.flags.f_contiguous and A.dtype==np.float64
    handle=cp.cuda.device.get_cublas_handle()
    one=np.array(1.)
    neg=np.array(-1.)
    pivmin=1e20
    for i in range(0,n,block):
        j=min(n,i+block)
        D=A[i:j,i:j]
        W=D.get(order='F')
        L,info=la.lapack.dpotrf(W,lower=True,overwrite_a=1,clean=0)
        if info:raise ArithmeticError(f'device Cholesky failure at {i+info}')
        pivmin=min(pivmin,np.min(np.diag(L)))
        D[...]=cp.asarray(L)
        if j==n:break
        B=A[j:,i:j]
        blas.dtrsm(handle,blas.CUBLAS_SIDE_RIGHT,blas.CUBLAS_FILL_MODE_LOWER,
                    blas.CUBLAS_OP_T,blas.CUBLAS_DIAG_NON_UNIT,n-j,j-i,one.ctypes.data,
                    D.data.ptr,n,B.data.ptr,n)
        C=A[j:,j:]
        if subtract is None:
            blas.dsyrk(handle,blas.CUBLAS_FILL_MODE_LOWER,blas.CUBLAS_OP_N,n-j,j-i,
                       neg.ctypes.data,B.data.ptr,n,one.ctypes.data,C.data.ptr,n)
        else:
            subtract(B,C)
    return float(pivmin)

class GPURows:
    def __init__(self,A,chunk=4096,max_gb=5.25,force_host=False,block=512):
        self.m,self.n=A.shape
        self.chunk=chunk;self.block=block
        self.slices=[slice(i,min(self.m,i+chunk)) for i in range(0,self.m,chunk)]
        self.H=cp.empty((self.n,self.n),'d',order='F')
        self.buf=cp.empty((min(self.m,chunk),self.n),'d')
        free=cp.cuda.runtime.memGetInfo()[0]
        allow=min(max_gb*2**30-self.H.nbytes-self.buf.nbytes,free-.8*2**30)
        if not force_host and A.nbytes<=allow:
            self.A=cp.asarray(A)
            self.host=None
        else:
            self.host=A
            self.panel=cp.empty_like(self.buf)
            count=int((allow-self.panel.nbytes)//(8*self.n*chunk))
            self.cached=min(self.m,chunk*max(0,count))
            self.A=cp.asarray(A[:self.cached])
        sync()
        print('device-resident rows',len(self.A),'of',self.m,'panel',chunk)
        memory()
    def right(self,r):
        if self.host is None:return (self.A@cp.asarray(r)).get()
        return self.host@r
    def left(self,l):
        if self.host is None:return (cp.asarray(l)@self.A).get()
        return l@self.host
    def form(self,D):
        v=cp.sqrt(cp.asarray(D))
        for i,sl in enumerate(self.slices):
            X=self.buf[:sl.stop-sl.start]
            if sl.stop<=len(self.A):Y=self.A[sl]
            else:
                Y=self.panel[:len(X)]
                # Synchronous host to device copy. No pinned staging area.
                cp.cuda.runtime.memcpy(Y.data.ptr,self.host[sl].ctypes.data,Y.nbytes,
                                       cp.cuda.runtime.memcpyHostToDevice)
            cp.multiply(v[sl,None],Y,out=X)
            syrk(X,self.H,float(i>0))
        return self.H

class SplitRows(GPURows):
    """Create rows directly in a device prefix and a CPU suffix."""
    def __init__(self,shape,chunk=2048,max_gb=5.25,block=512):
        self.m,self.n=shape
        self.chunk=chunk
        self.block=block
        self.slices=[slice(i,min(self.m,i+chunk)) for i in range(0,self.m,chunk)]
        size=8*self.n
        total=min(max_gb*2**30,cp.cuda.runtime.memGetInfo()[0]-1.0*2**30)
        allow=total-self.n*size-chunk*size
        if allow<chunk*size:raise MemoryError('not enough room for the normal equations')
        self.cached=self.m if self.m*size<=allow else max(0,int(allow//(chunk*size)-1)*chunk)
        self.host=np.empty((self.m-self.cached,self.n),'d')
        self.A=cp.empty((self.cached,self.n),'d')
        self.H=cp.empty((self.n,self.n),'d',order='F')
        self.buf=cp.empty((chunk,self.n),'d')
        self.panel=cp.empty_like(self.buf) if self.cached<self.m else None
        self.stats=[]
        print('resident',self.cached,'of',self.m,'host GB',self.host.nbytes/2**30,flush=True)
        memory()
    def put(self,sl,R):
        assert R.shape==(sl.stop-sl.start,self.n) and R.dtype==np.float64 and R.flags.c_contiguous
        if sl.start<self.cached:
            r=min(self.cached,sl.stop)-sl.start
            cp.cuda.runtime.memcpy(self.A[sl.start:].data.ptr,R.ctypes.data,r*self.n*8,
                                   cp.cuda.runtime.memcpyHostToDevice)
        else:r=0
        if sl.stop>self.cached:
            self.host[sl.start+r-self.cached:sl.stop-self.cached]=R[r:]
    def left(self,l):
        if self.cached==0:return l@self.host
        y=cp.asarray(l[:self.cached])@self.A
        if self.m==self.cached:return y.get()
        return l[self.cached:]@self.host+y.get()
    def right(self,r):
        if self.cached==0:return self.host@r
        y=self.A@cp.asarray(r)
        if self.m==self.cached:return y.get()
        x=self.host@r
        return np.r_[y.get(),x]
    def form(self,D):
        v=cp.sqrt(cp.asarray(D))
        for i,sl in enumerate(self.slices):
            X=self.buf[:sl.stop-sl.start]
            if sl.stop<=self.cached:Y=self.A[sl]
            else:
                Y=self.panel[:len(X)]
                cp.cuda.runtime.memcpy(Y.data.ptr,self.host[sl.start-self.cached:].ctypes.data,
                                       Y.nbytes,cp.cuda.runtime.memcpyHostToDevice)
            cp.multiply(v[sl,None],Y,out=X)
            syrk(X,self.H,float(i>0))
        return self.H

class DeviceSystem(Equations):
    def __init__(self,A,sc,D,reg=0.,refine=0):
        self.A=A;self.sc=sc;self.D=D;self.refine=refine
        t=time.monotonic()
        H=A.form(D)
        sync();t1=time.monotonic()
        if hasattr(A,'addscale'):
            A.addscale(sc,H)
        else:
            for b,B,C,v,W in sc.frames:
                H[b.sl,b.sl]+=cp.asarray(transform_matrix(b,W))
        diag=H.ravel(order='F')[::A.n+1]
        diag[sc.cone.tail]+=cp.asarray(sc.tv)
        scale=1/cp.sqrt(diag)
        H*=scale[:,None]
        H*=scale[None,:]
        diag+=reg
        self.asc=scale.get()
        t2=time.monotonic()
        self.dr=cholesky(H,A.block,getattr(A,'subtract_gram',None))
        self.L=H
        self.vec=cp.empty((A.n,1),'d')
        sync()
        if hasattr(A,'stats'):A.stats.append((t1-t,t2-t1,time.monotonic()-t2))
    def trisol(self,r):
        H=self.L;n=len(H)
        handle=cp.cuda.device.get_cublas_handle()
        one=np.array(1.)
        Y=self.vec
        Y[:,0]=cp.asarray(r*self.asc)
        for trans in [blas.CUBLAS_OP_N,blas.CUBLAS_OP_T]:
            blas.dtrsm(handle,blas.CUBLAS_SIDE_LEFT,blas.CUBLAS_FILL_MODE_LOWER,
                       trans,blas.CUBLAS_DIAG_NON_UNIT,n,1,one.ctypes.data,
                       H.data.ptr,n,Y.data.ptr,n)
        return Y[:,0].get()*self.asc

def test(test_host=False):
    from model import Kernel
    K=Kernel(8,10)
    c=Cone(K.blocks,K.n+2)
    rng=np.random.default_rng(726115)
    A=rng.normal(size=(1123,c.n))
    X=GPURows(A,chunk=123,force_host=test_host,max_gb=0.003 if test_host else 3.,block=128)
    X.stats=[]
    p,y=c.init(rng.normal(size=c.n),.05,1.7)
    sc=Scaling(c,p,y)
    d=rng.uniform(.05,.8,size=len(A))
    rhs=rng.normal(size=c.n)
    eq=DeviceSystem(X,sc,d,reg=0)
    sol=eq.trisol(rhs)
    err=rhs-A.T@(d*(A@sol))-sc.apply(sol)
    ref=Equations(Rows(A),sc,d).trisol(rhs)
    print('residual',abs(err).max(),'reference',abs(ref-sol).max(),'min pivot',eq.dr,'times',X.stats)
    assert np.max(abs(err))<1.e-10 and abs(ref-sol).max()<1.e-11
if __name__=='__main__':
    test();test(True)
