"""Optional accelerator for exploratory solves, using CuPy and int8 tensor products.
Only the normal-equation preconditioner uses the split approximation. The
predictor and corrector residuals use the original float64 rows. A standalone
exact verifier is always essential.
"""
import sys
from gpuip import *
from int8test import gemm

src=r'''
extern "C" __global__ void addscale(double* H, const double* W, const int* ix,
                         const int* jx, const double* sc, int ld, int d, int n) {
    int a=blockIdx.x*32+threadIdx.x;
    int b=blockIdx.y*8+threadIdx.y;
    if(a<n && b<n && a>=b) {
        int i=ix[a],j=jx[a],p=ix[b],q=jx[b];
        double u=W[i*d+p]*W[j*d+q];
        if(p!=q) u+=W[i*d+q]*W[j*d+p];
        H[a+b*ld]+=u*(sc[a]/sc[b]);
    }
}
extern "C" __global__ void normpanel(const double* src,const double* v,double* cap,
                                      int n,int m,int ld) {
    __shared__ double sh[16][64];
    int j=blockIdx.x*64+threadIdx.x;
    double s=0;
    if (j<n) for(int i=threadIdx.y;i<m;i+=16)
        s=fmax(s,fabs(src[(long long)i*ld+j]*v[i]));
    sh[threadIdx.y][threadIdx.x]=s;
    __syncthreads();
    if(threadIdx.y==0 && j<n) {
        s=0;
        for(int i=0;i<16;i++) s=fmax(s,sh[i][threadIdx.x]);
        cap[j]=(s>0?s/123.:1.);
    }
}
extern "C" __global__ void splitpanel(const double* src, const double* v, const double* cap,
                         signed char* out, int n, int m, int pitch, int digits, int ld) {
    __shared__ double sh[32][33];
    int i=blockIdx.y*32+threadIdx.y;
    int j=blockIdx.x*32+threadIdx.x;
    for(int k=0;k<32;k+=8) {
        double u=(i+k<m && j<n ? src[(long long)(i+k)*ld+j]*v[i+k]/cap[j] : 0.);
        sh[threadIdx.y+k][threadIdx.x]=u;
    }
    __syncthreads();
    i=blockIdx.y*32+threadIdx.x;
    j=blockIdx.x*32+threadIdx.y;
    for(int k=0;k<32;k+=8) {
        int idx=(j+k)*2*digits*pitch+i;
        double z=sh[threadIdx.x][threadIdx.y+k];
        for(int a=0;a<digits;a++) {
            int h=__double2int_rn(z);
            out[idx+a*pitch]=h;
            out[idx+(2*digits-1-a)*pitch]=h;
            z=(z-(double)h)*252.;
        }
    }
}
extern "C" __global__ void collect(const int* val, double* H, const double* cap, int n,
                      int start, int leading, double scale, int isfirst, int ld) {
    int i=start+blockIdx.x*128+threadIdx.x;
    int j=start+blockIdx.y;
    if(i>=j && i<n) {
        int ij=(i-start)+(j-start)*leading;
        int h=i+ld*j;
        double mul=cap[i]*cap[j]*scale;
        H[h]=mul*(double)val[ij]+(isfirst?0.:H[h]);
    }
}
'''
addscale=cp.RawKernel(src,'addscale')
normpanel=cp.RawKernel(src,'normpanel')
splitpanel=cp.RawKernel(src,'splitpanel')
collect=cp.RawKernel(src,'collect')
def pad(n,m=128):return m*((n+m-1)//m)
class TensorRows(SplitRows):
    def __init__(self,shape,chunk=2048,max_gb=5.25,block=512,digits=7,width=2048):
        self.m,self.n=shape
        n=pad(self.n)
        k=self.digits=digits
        assert chunk%32==0 and k*chunk*126*126<2**31 and 2*k*n*chunk<2**31 and self.n**2<2**31
        self.chunk=chunk;self.block=block
        self.width=width
        self.slices=[slice(i,min(self.m,i+chunk)) for i in range(0,self.m,chunk)]
        total=min(max_gb*2**30,cp.cuda.runtime.memGetInfo()[0]-1.1*2**30)
        fixed=self.n*self.n*8+n*chunk*2*k+width*n*4
        room=(total-fixed)//(8*self.n)
        if room<chunk:raise MemoryError((fixed,room,chunk))
        self.cached=self.m if room>=self.m else max(0,int(room//chunk-1)*chunk)
        self.host=np.empty((self.m-self.cached,self.n),'d')
        self.A=cp.empty((self.cached,self.n),'d')
        self.H=cp.empty((self.n,self.n),'d',order='F')
        self.panel=cp.empty((chunk,self.n),'d') if self.cached<self.m else None
        self.T=cp.empty((n,chunk*2*k),'b')
        self.C=cp.empty((n,width),dtype=cp.int32,order='F')
        self.cap=cp.empty(n,'d')
        self.vones=cp.ones(block,'d')
        self.stats=[]
        print('split tensor resident',self.cached,'of',self.m,'host GB',self.host.nbytes/2**30,'digits',k,'chunk',chunk,flush=True)
        memory()
    def form(self,D):
        v=cp.sqrt(cp.asarray(D))
        k=self.digits;chunk=self.chunk
        n=self.n;b=pad(n)
        for sl in self.slices:
            m=sl.stop-sl.start
            if sl.stop<=self.cached:Y=self.A[sl]
            else:
                Y=self.panel[:m]
                cp.cuda.runtime.memcpy(Y.data.ptr,self.host[sl.start-self.cached:].ctypes.data,
                                       Y.nbytes,cp.cuda.runtime.memcpyHostToDevice)
            self.panel_add(Y,v[sl],self.H,1.,sl.start==0)
        return self.H
    def panel_add(self,Y,V,H,sign,first):
        # Increment a strided lower triangle by a scaled panel Gram matrix.
        m,n=Y.shape
        b=pad(n)
        ld=Y.strides[0]//8
        lh=H.strides[1]//8
        assert H.shape==(n,n) and H.strides[0]==8 and Y.strides[1]==8 and len(V)>=m
        chunk=pad(m,32);k=self.digits
        assert chunk<=self.chunk
        normpanel((b//64,),(64,16),(Y,V,self.cap,np.int32(n),np.int32(m),np.int32(ld)))
        splitpanel((b//32,chunk//32),(32,8),(Y,V,self.cap,self.T,np.int32(n),np.int32(m),
                    np.int32(chunk),np.int32(k),np.int32(ld)))
        # Digits are contiguous at stride 2*k*chunk, even if the panel is short.
        T=self.T.ravel()[:b*chunk*2*k].reshape(b,-1)
        for start in range(0,b,self.width):
            width=min(b-start,self.width)
            for a in range(k):
                gemm(T[start:],T[start:start+width],self.C,(a+1)*chunk,(2*k-a-1)*chunk)
                collect(((b-start)//128,width),(128,),(self.C,H,self.cap,np.int32(n),np.int32(start),
                      np.int32(len(self.C)),np.float64(sign*252.**(-a)),np.int32(first and a==0),np.int32(lh)))
    def addscale(self,sc,H):
        if not hasattr(self,'maps'):
            self.maps=[(cp.asarray(b.i,dtype='i'),cp.asarray(b.j,dtype='i'),cp.asarray(b.scale,dtype='d'))
                       for b,B,C,v,W in sc.frames]
        for (b,B,C,v,W),(I,J,S) in zip(sc.frames,self.maps):
            addscale((pad(b.size,32)//32,pad(b.size,8)//8),(32,8),(H[b.sl,b.sl],
                cp.asarray(np.ascontiguousarray(W)),I,J,S,np.int32(len(H)),np.int32(b.dim),np.int32(b.size)))
    def subtract_gram(self,B,C):
        self.panel_add(B.T,self.vones,C,-1.,False)
def test(m,n,d,width,chunk):
    rng=np.random.default_rng(143)
    X=TensorRows((m,n),chunk,digits=d,width=width,max_gb=1.)
    A=rng.normal(size=(m,n))*10.**rng.uniform(-2,2,n)
    A[:,7]=0.
    X.put(slice(0,m),A)
    D=10.**rng.uniform(-6,6,m)
    X.form(D)
    sync()
    t=time.monotonic()
    H=X.form(D)
    sync()
    delta=time.monotonic()-t
    print('effective GF/s',1e-9*n*n*m/delta,'time',delta)
    h=H.get()
    U=A*np.sqrt(D)[:,None]
    ids=np.r_[0,7,n-1,rng.integers(0,n,24)]
    P=U[:,ids].T@U
    R=h[ids,:].copy() # overwritten below for upper triangle
    for j,i in enumerate(ids):R[j,i+1:]=h[i+1:,i]
    s=np.maximum(np.linalg.norm(U,axis=0),1e-100)
    err=abs(P-R)/(s[ids,None]*s[None,:])
    print('max normalized error',err.max(),'percentiles',np.percentile(err,[20,50,95,99,99.9,100]))
    assert err.max()<5e-14
    P=cp.asarray(rng.normal(size=(n,n)),order='F')
    a=P.get()
    t=time.monotonic()
    for i in range(0,n-1,X.block):
        j=min(n-1,i+X.block)
        X.subtract_gram(P[j:,i:j],P[j:,j:])
        sync()
        r=P.get()
        # Compare selected columns only against numpy.
        for col in [j,(n+j)//2]:
            ref=a[col:,col]-a[col:,i:j]@a[col,i:j]
            assert abs(ref-r[col:,col]).max()<1e-12*max(1.,abs(ref).max())
        a=r
        if i>n//3:break
    print('strided Gram subtraction checks passed in',time.monotonic()-t)
if __name__=='__main__':test(*map(int,sys.argv[1:]))
