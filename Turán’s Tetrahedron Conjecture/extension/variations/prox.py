"""Numerical tangent maps for factor movement. No numerical result certifies a bound."""
from gram import *
from scipy import linalg
import math
px=ct.CDLL(str(DIR/('prox.dll' if os.name=='nt' else 'prox.so')))
def cc(name,*args):
    getattr(px,name)(*(ptr(a) if isinstance(a,np.ndarray) else int(a) for a in args))
start=time.monotonic()
def log(*args):print("%7.2f"%(time.monotonic()-start),*args,flush=True)
def stats(x):
    return np.round(np.percentile(x,[0,1,10,50,90,99,100]),9)
def moments(file):
    data=json.loads(Path(file+'.json').read_text())
    h,L,n,s=scores()
    sh=1+np.array(data['shift'])/1e12
    n=h.astype(float)
    n=np.bitwise_count(h).astype(float)/35+L@(sh**2)
    raw=np.fromfile(ROOT/'correia'/'moments.bin',dtype='<i8').reshape(-1,7)
    mixed=np.fromfile(DIR/'mixed.bin',dtype='<i8').reshape(-1,9)
    assert (raw[:,0]==h).all() and (mixed[:,0]==h).all()
    def I(r,c):
        # two signed words to signed 128
        return r[:,c].astype('u8').astype(float)+r[:,c+1].astype(float)*2.**64
    nr=n+raw[:,1]/(105*1e11)-(I(raw,3)+2*(I(mixed,1)+I(mixed,5)))/(5040e18)
    dr=1+raw[:,2]/(105*1e11)-(I(raw,5)+2*(I(mixed,3)+I(mixed,7)))/(5040e18)
    log('starting max and minimum denominator',max(nr/dr),min(dr))
    return h,nr,dr,sh
class Map:
    def __init__(self,a,B,rowpower=0.,maskrows=None):
        self.a=a
        A=self.A=a.csr(B)
        n=self.n=A.shape[0];m=a.n
        ri=np.repeat(np.arange(A.shape[0]),np.diff(A.indptr))
        idx=A.indices//m
        pairs=idx*n+ri
        perm=np.argsort(pairs,kind='stable')
        grouped,indptr=np.unique(pairs[perm],return_index=True)
        self.groups=np.r_[0,np.bincount(grouped//n,minlength=m).cumsum()].astype('i4')
        self.sub=[(grouped%n).astype('i4'),np.r_[indptr,len(pairs)].astype('i4'),(A.indices[perm]%m).astype('i4'),A.data[perm]]
        base=a.aut.min(axis=0)
        mult=self.mult=np.bincount(base,minlength=m).astype('i4')
        assert ((np.arange(m)==base)==(mult>0)).all()
        freq=np.maximum(1,np.diff(self.groups))
        self.w=(freq/freq.max())**rowpower
        if maskrows is not None:self.w*=maskrows[base]
    def addK(self,V,K):
        a=self.a
        if a.k==1:
            grad=self.A.toarray().reshape(self.n,a.n,a.n)@V
            J=(2*grad*np.sqrt(self.w)[None,:,None]).reshape(self.n,-1)
            K+=J@J.T
            return np.square(J).sum(axis=1)
        gram=a.vals(V@V.T)
        gram=gram[a.ix]*a.den
        diag=np.zeros(self.n)
        cc('scatterK',self.n,a.n,self.groups,*self.sub,gram,self.w,self.mult,K,diag)
        return diag
    def quad(self,U,V):
        # A is symmetrized over simultaneous automorphisms and transpose.
        return self.A@((U@V.T).ravel())
    def move(self,V,delta):
        return (self.A.T@delta).reshape(self.a.n,self.a.n)@V*(2*self.w[:,None])
    def exact_deriv(self,V,delta):
        return 2*self.quad(V,self.move(V,delta))
class Model:
    def __init__(self,h,atlas,V,t,include=(1,5),power=0.,factors=(1,1,1,1),partial=0):
        self.h=h;self.n=n=len(h);self.atlas=atlas;self.t=t
        self.B=B=atlas.sparse(h)
        self.F=build_matrix(features(h,5),32768)
        self.weights=np.ascontiguousarray(self.F@degree(t))
        self.m={}
        self.V=V
        self.ww=factors[-1]
        for j,a in enumerate(atlas.blocks):
            if a.k not in include:continue
            use=None
            if partial and a.k==3:
                use=(np.arange(a.n)%partial==0)
            z=self.m[j]=Map(a,B,power,use)
            z.w*=factors[a.k//2]
    def kernel(self,debug=True):
        n=self.n
        K=np.zeros((n,n))
        diag=np.zeros(n)
        last=1
        for j,b in self.m.items():
            k=b.a.k
            if (k!=last):
                log('k',last,'diag',stats(diag))
                diag[:]=0;last=k
            diag+=b.addK(self.V[j],K)
        log('k',last,'diag',stats(diag))
        cc('reflection',n,K)
        K+=self.ww*(self.weights@self.weights.T)
        log('total diag',stats(K.diagonal()))
        if debug:
            z=np.random.default_rng(42).normal(size=n)
            prediction,_=self.predict(self.move(z))
            residual=K@z-prediction
            log('gradient check',np.max(np.abs(residual)))
            assert abs(residual).max()<1.e-9*max(1,abs(prediction).max())
        return K
    def move(self,alpha):
        return ({j:b.move(self.V[j],alpha) for j,b in self.m.items()},self.ww*(self.weights.T@alpha))
    def predict(self,move):
        vectors,v=move
        lin=self.weights@v
        quad=np.zeros(self.n)
        for j,b in self.m.items():
            lin+=2*b.quad(self.V[j],vectors[j])
            quad+=b.quad(vectors[j],vectors[j])
        return lin,quad
def profile(N=6550,include='15',reg=1.e-12,partial=0):
    h,n,d,sh=moments('first039')
    atlas=Atlas()
    V=[b.V*sh[b.k//2] for b in atlas.blocks]
    ix=np.argsort(-n/d)[:N]
    t=max(n/d)
    log('setting up',N,'lowest',min(n[ix]/d[ix]))
    m=Model(h[ix],atlas,V,t,tuple(map(int,include)),partial=partial)
    log('ready')
    K=m.kernel()
    log('K size',K.nbytes)
    K.flat[::N+1]+=reg
    z=linalg.cho_factor(K,lower=False,overwrite_a=True,check_finite=False)
    log('Cholesky',stats(z[0].diagonal()))
    y=linalg.cho_solve(z,d[ix],check_finite=False)
    log('all-active gradient norm',1/np.sqrt(y@d[ix]),'coefficients',stats(y),'neg',sum(y<0),'mass',sum(y))
    delta=m.move(y*1.e-6)
    lin,quad=m.predict(delta)
    log('lin',stats(lin),'quad',stats(quad),'factor change',max(abs(v).max() for v in delta[0].values()),'degree change',abs(delta[1]).max())
if __name__=='__main__':profile(int(sys.argv[1]),sys.argv[2],float(sys.argv[3]),int(sys.argv[4]) if len(sys.argv)>4 else 0)
