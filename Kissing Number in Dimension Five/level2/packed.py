"""Block-column packed normal equations for larger exploratory programs.
The matrix is stored in vertical panels. No entries above a diagonal panel
are allocated. The same tensor preconditioner and float64 residual checks
are used as for the full GPU matrix.
"""
from tensorrows import *
from ipm import Equations

src2=r'''
extern "C" __global__ void collect2(const int* val, double* H, const double* cap, const int* off,
                      int n, int shift, int start, int leading, double scale, int isfirst) {
    int i=start+blockIdx.x*128+threadIdx.x;
    int j=start+blockIdx.y;
    if(i>=j && i<n) {
        int ij=(i-start)+(j-start)*leading;
        int h=off[j+shift]+i+shift;
        double mul=cap[i]*cap[j]*scale;
        H[h]=mul*(double)val[ij]+(isfirst?0.:H[h]);
    }
}
extern "C" __global__ void addscale2(double* H, const double* W, const int* ix,
                         const int* jx, const double* sc, const int* off, int start, int d, int n) {
    int a=blockIdx.x*32+threadIdx.x;
    int b=blockIdx.y*8+threadIdx.y;
    if(a<n && b<n && a>=b) {
        int i=ix[a],j=jx[a],p=ix[b],q=jx[b];
        double u=W[i*d+p]*W[j*d+q];
        if(p!=q) u+=W[i*d+q]*W[j*d+p];
        H[start+a+off[start+b]]+=u*(sc[a]/sc[b]);
    }
}
extern "C" __global__ void equilibrate2(double* H,const double* sc,const int* off,
                          int n,double reg) {
    int i=blockIdx.x*128+threadIdx.x;
    int j=blockIdx.y;
    if(i>=j && i<n) {
        int k=i+off[j];
        H[k]=(H[k]*sc[i])*sc[j]+(i==j ? reg:0.);
    }
}
'''
collect2=cp.RawKernel(src2,'collect2')
addscale2=cp.RawKernel(src2,'addscale2')
equilibrate2=cp.RawKernel(src2,'equilibrate2')
class PackedRows(TensorRows):
    fast_basis=True
    def __init__(self,shape,chunk=2048,max_gb=5.25,block=768,digits=7,width=1536,slim=0):
        self.m,self.n=shape
        n=pad(self.n);m=self.m
        k=self.digits=digits
        assert pad(block,32)<=chunk and chunk%32==0 and width%128==0
        assert k*chunk*126*126<2**31 and 2*k*n*chunk<2**31 and self.n**2<2**31
        self.block=block;self.chunk=chunk;self.width=width
        self.slices=[slice(i,min(m,i+chunk)) for i in range(0,m,chunk)]
        self.tiles=[]
        offsets=[];pos=0
        for i in range(0,self.n,block):
            j=min(i+block,self.n)
            off=pos
            for col in range(i,j):
                offsets.append(pos-i)
                pos+=self.n-i
            self.tiles.append((i,j,off,pos))
        self.off=cp.asarray(offsets,dtype=cp.int32)
        self.dd=self.off+cp.arange(self.n,dtype=cp.int32)
        if pos>=2**31:raise OverflowError('packed dimension')
        total=min(max_gb*2**30,cp.cuda.runtime.memGetInfo()[0]-1.15*2**30)
        fixed=pos*8+n*chunk*2*k+width*n*4
        room=(total-fixed)//(8*self.n)
        if room<chunk:raise MemoryError((fixed,room,chunk))
        self.cached=m if room>=m else max(0,int(room//chunk-1)*chunk)
        self.slim=slim
        if slim:
            from slim import Slim
            self.host=Slim((m-self.cached,self.n),slim)
        else:self.host=np.empty((m-self.cached,self.n),'d')
        self.A=cp.empty((self.cached,self.n),'d')
        self.H=cp.empty(pos,'d')
        self.panel=cp.empty((chunk,self.n),'d') if self.cached<m else None
        self.T=cp.empty((n,chunk*2*k),'b')
        self.C=cp.empty((n,width),dtype=cp.int32,order='F')
        self.cap=cp.empty(n,'d')
        self.vones=cp.ones(block,'d')
        self.stats=[]
        print('packed tensor resident',self.cached,'of',m,'host GiB',self.host.nbytes/2**30,
              'H GiB',pos*8/2**30,'digits',k,'chunk',chunk,flush=True)
        memory()
    def form(self,D):
        if not self.slim:return super().form(D)
        v=cp.sqrt(cp.asarray(D))
        for sl in self.slices:
            if sl.stop<=self.cached:Y=self.A[sl]
            else:
                Y=self.panel[:sl.stop-sl.start]
                self.host.put_on_device(slice(sl.start-self.cached,sl.stop-self.cached),Y,self.T)
            self.panel_add(Y,v[sl],self.H,1.,sl.start==0)
        return self.H
    def panel_add(self,Y,V,H,sign,first,shift=0):
        m,n=Y.shape
        b=pad(n)
        ld=Y.strides[0]//8
        assert Y.strides[1]==8 and len(V)>=m and shift+n==self.n
        chunk=pad(m,32);k=self.digits
        assert chunk<=self.chunk
        normpanel((b//64,),(64,16),(Y,V,self.cap,np.int32(n),np.int32(m),np.int32(ld)))
        splitpanel((b//32,chunk//32),(32,8),(Y,V,self.cap,self.T,np.int32(n),np.int32(m),
                    np.int32(chunk),np.int32(k),np.int32(ld)))
        T=self.T.ravel()[:b*chunk*2*k].reshape(b,-1)
        for start in range(0,b,self.width):
            width=min(b-start,self.width)
            for a in range(k):
                gemm(T[start:],T[start:start+width],self.C,(a+1)*chunk,(2*k-a-1)*chunk)
                collect2(((b-start)//128,width),(128,),(self.C,H,self.cap,self.off,np.int32(n),
                        np.int32(shift),np.int32(start),np.int32(len(self.C)),
                        np.float64(sign*252.**(-a)),np.int32(first and a==0)))
    def addscale(self,sc):
        if not hasattr(self,'maps'):
            self.maps=[(cp.asarray(b.i,dtype='i'),cp.asarray(b.j,dtype='i'),cp.asarray(b.scale,dtype='d'))
                       for b,B,C,v,W in sc.frames]
        for (b,B,C,v,W),(I,J,S) in zip(sc.frames,self.maps):
            addscale2((pad(b.size,32)//32,pad(b.size,8)//8),(32,8),(self.H,
                cp.asarray(np.ascontiguousarray(W)),I,J,S,self.off,np.int32(b.pos),np.int32(b.dim),np.int32(b.size)))
        self.H[self.dd[sc.cone.tail]]+=cp.asarray(sc.tv)
    def panels(self):
        for i,j,a,b in self.tiles:yield i,j,self.H[a:b].reshape(self.n-i,j-i,order='F')
    def factor(self):
        handle=cp.cuda.device.get_cublas_handle()
        one=np.array(1.,dtype='d')
        diag_min=1.e30
        for i,j,B in self.panels():
            D=B[:j-i,:]
            M=D.get(order='F')
            L,status=la.lapack.dpotrf(M,lower=1,overwrite_a=1,clean=0)
            if status:raise ArithmeticError(f'Cholesky failure at {i+status}')
            diag_min=min(diag_min,np.min(np.diag(L)))
            D[...]=cp.asarray(L)
            if j==self.n:break
            R=B[j-i:,:]
            blas.dtrsm(handle,blas.CUBLAS_SIDE_RIGHT,blas.CUBLAS_FILL_MODE_LOWER,
                        blas.CUBLAS_OP_T,blas.CUBLAS_DIAG_NON_UNIT,self.n-j,j-i,one.ctypes.data,
                        D.data.ptr,self.n-i,R.data.ptr,self.n-i)
            self.panel_add(R.T,self.vones,self.H,-1.,False,j)
        return float(diag_min)

class PackedSystem(Equations):
    def __init__(self,A,sc,D,reg=0.,refine=0):
        self.A=A;self.D=D;self.sc=sc;self.refine=refine
        t=time.monotonic()
        A.form(D)
        sync();t1=time.monotonic()
        A.addscale(sc)
        scale=1/cp.sqrt(A.H[A.dd])
        equilibrate2(((A.n+127)//128,A.n),(128,),(A.H,scale,A.off,np.int32(A.n),np.float64(reg)))
        self.asc=scale.get()
        t2=time.monotonic()
        self.dr=A.factor()
        self.tiles=list(A.panels())
        self.sol=cp.empty(A.n,'d')
        sync();A.stats.append((t1-t,t2-t1,time.monotonic()-t2))
    def trisol(self,r):
        x=self.sol
        x[...]=cp.asarray(r*self.asc)
        n=len(x)
        one=np.array(1.,dtype='d')
        neg=np.array(-1.,dtype='d')
        h=cp.cuda.device.get_cublas_handle()
        for trans,items in [(blas.CUBLAS_OP_N,self.tiles),(blas.CUBLAS_OP_T,reversed(self.tiles))]:
            for i,j,B in items:
                v=x[i:j]
                a=x[j:]
                if j<n and trans==blas.CUBLAS_OP_T:
                    blas.dgemv(h,trans,n-j,j-i,neg.ctypes.data,B[j-i:].data.ptr,n-i,a.data.ptr,
                               1,one.ctypes.data,v.data.ptr,1)
                blas.dtrsm(h,blas.CUBLAS_SIDE_LEFT,blas.CUBLAS_FILL_MODE_LOWER,
                           trans,blas.CUBLAS_DIAG_NON_UNIT,j-i,1,one.ctypes.data,
                           B.data.ptr,n-i,v.data.ptr,j-i)
                if j<n and trans==blas.CUBLAS_OP_N:
                    blas.dgemv(h,trans,n-j,j-i,neg.ctypes.data,B[j-i:].data.ptr,n-i,v.data.ptr,
                               1,one.ctypes.data,a.data.ptr,1)
        return x.get()*self.asc

def test(slim=0):
    from ipm import Cone,Scaling,Rows
    from model import Kernel
    K=Kernel(8,10)
    cone=Cone(K.blocks,K.n+35)
    print('n',cone.n)
    m=3135
    r=np.random.default_rng(1323)
    A=r.normal(size=(m,cone.n))
    # Force a CPU suffix even in a small example.
    R=PackedRows(A.shape,chunk=512,block=384,digits=7,width=512,max_gb=.020,slim=slim)
    for i in range(0,m,173):
        sl=slice(i,min(m,i+173))
        R.put(sl,A[sl])
    D=r.uniform(.1,.8,size=m)
    p,y=cone.init(r.normal(size=cone.n),.05,1.7)
    sc=Scaling(cone,p,y)
    b=r.normal(size=cone.n)
    v=r.normal(size=m)
    X=A if not slim else np.concatenate([A[:R.cached],R.host.decompress()])
    assert max(abs(R.left(v)-v@X))<1e-9 and max(abs(R.right(b)-X@b))<1e-9
    eq=PackedSystem(R,sc,D,reg=0)
    s=eq.trisol(b)
    ref=Equations(Rows(X),sc,D).trisol(b)
    err=X.T@(D*(X@s))+sc.apply(s)-b
    print('residual',abs(err).max(),'max solve difference',abs(s-ref).max(),'times',R.stats)
    assert abs(err).max()<2.e-10 and abs(s-ref).max()<1.e-11
if __name__=='__main__':test(int(sys.argv[1]) if len(sys.argv)>1 else 0)
