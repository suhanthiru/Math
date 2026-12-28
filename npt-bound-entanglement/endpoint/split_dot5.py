"""Split direct dot products with an exact leading grid. Binary64 model.
The routines here do not use a bound supplied by an optimization routine.
"""
from precise_cut5 import *
from math import frexp,ldexp

def grid(X,p):
    # p <= 52. The largest high part is <= 2**p grid units.
    assert 4<=p<=52 and X.dtype==np.float64
    m=float(np.max(np.abs(X),initial=0.))
    assert np.isfinite(m) and m<1.e12
    e=max(-500,frexp(m)[1]-p)
    H=np.rint(X*ldexp(1.,-e))*ldexp(1.,e)
    # H is zero or within a factor two of X. Subtraction is exact.
    return H,X-H
def sparsegrid(A,p):
    B,C=grid(A.data,p)
    return tuple(csr_matrix((Z,A.indices,A.indptr),shape=A.shape) for Z in (B,C))

class Dot:
    """Multiply a sparse matrix on the left, bounding Frobenius error."""
    def __init__(self,A):
        self.w=w=max(1,width(A))
        self.q=(53-(w-1).bit_length()+2)//2
        self.p=53-(w-1).bit_length()-self.q
        assert min(self.p,self.q)>=16 and w*(1<<(self.p+self.q))<=1<<53
        self.H,self.L=sparsegrid(A,self.p)
        self.h=beta(self.H);self.l=beta(self.L)
    def __call__(self,X):
        A,B=grid(X,self.q)
        # Every term and partial sum of Y is exact, in any order.
        Y=self.H@A
        del A
        e=1.002*(self.w+2)*u*(self.h*fro(B)+self.l*fro(X))
        Y+=(self.H@B)+(self.L@X)
        return Y,1.002*(e+u*fro(Y))+1.e-70

def densegram(K):
    # Form KK^t with an exact leading product.
    w=max(K.shape[1],1)
    p=(53-(w-1).bit_length())//2
    assert 16<=p and w*(1<<(2*p))<=1<<53
    A,B=grid(K,p)
    G=(A@A.T)+((B@K.T)+(A@B.T))
    e=(w+2)*u*fro(B)*(fro(K)+fro(A))+u*fro(G)
    return G,1.003*e+1.e-70

def tight_kernels(z,a,n):
    R=z[a+'r'];p=0
    X=np.zeros((n,n))
    e=0.
    for j,(b,r) in enumerate(R):
        b=int(b);r=int(r)
        assert b>0 and r>0
        K=z[a+'g%d'%j]
        assert K.ndim==2 and K.shape[1]<=5000
        assert K.shape[0]==r and K.dtype==np.float64 and np.all(np.isfinite(K))
        G,c=densegram(K)
        for t in range(b):
            X[p:p+r,p:p+r]=-G
            p+=r
        e+=b*c*c
    assert p==n
    return X,1.001*sqrt(e)+1.e-70

def avg(X,ix,l):
    # For one qubit pair, at most 24 terms share an index.
    assert np.max(l)<=24
    A,B=grid(X.ravel(),47)
    z=np.bincount(ix,weights=A,minlength=len(l))
    z+=np.bincount(ix,weights=B,minlength=len(l))
    z/=l
    # Perturbations are measured after replication to the full matrix.
    norm2=float(l@np.square(z))
    return z,norm2,1.003*u*(25*fro(B)+2*sqrt(norm2))+1.e-70

def tight_block(V,H,L,A,B,buf):
    ix,l=index_map(sizes(L,A))
    ids=local_index(L,A)
    assert len(ids)==len(l)
    d=isqrt(len(ix));m=len(B.groups[L[-1]])
    assert V.shape==(d*m,len(H)) and len(ix)==d*d
    sl=B.ranges[L[-1]]
    Z=np.empty((len(l),m*m))
    n2=ex=ey=ez=0.
    D=[Dot(V[j::m]) for j in range(m)]
    for j in range(m):
        X,e=D[j](H)
        X=np.ascontiguousarray(X.T)
        ex+=e*e
        for i in range(m):
            T,h=D[i](X)
            ey+=h*h
            Z[:,i*m+j],a,b=avg(T,ix,l)
            n2+=a
            ez+=b*b
            del T
        del X
    buf[ids,sl]=Z
    return n2,1.003*(1.001*sqrt(ex)+sqrt(ey)+sqrt(ez))+1.e-60

def tight_gram(file,r,c,buf):
    A=model(3,r,c);B=model(2,r,c)
    n2=0.;e2=0.;d=0.;loc=0.
    buf.fill(0)
    start=perf_counter()
    with np.load(file,allow_pickle=False) as z:
        seen=set()
        for i,t in enumerate(z['labels']):
            L=parse(t)
            assert L[:-1]==tuple(sorted(L[:-1])) and L not in seen
            seen.add(L)
            a='k%d_'%i
            V=mat(z,a)
            assert max(V.shape)<50000 and abs(V.data).max(initial=0)<1.e6
            H,e=tight_kernels(z,a,V.shape[1])
            d=max(d,neariso(V))
            h,g=tight_block(V,H,L,A,B,buf)
            e=1.003*e+g
            n2+=orbit_size(L)*h
            e2+=orbit_size(L)*e*e
            loc=max(loc,e/sqrt(dd(L)))
            del H,V
    print('split Gram',file,'norm',sqrt(n2),'orthogonality error',d,'HS err',sqrt(e2),'local max',loc,'sec',round(perf_counter()-start,3),flush=True)
    return 1.001*sqrt(n2)+1.e-60,1.001*sqrt(e2)+1.e-55,1.001*loc+1.e-55

def check():
    rng=np.random.default_rng(15231)
    for m,n,k in [(3,4,5),(87,103,51),(501,401,103)]:
        a=rng.normal(size=(m,n))
        b=rng.normal(size=(n,k))
        H,e=Dot(csr_matrix(a))(b)
        G,g=densegram(a)
        print('dot and Gram',m,e,g,fro(a@b-H),fro(G-a@a.T))
    path=Path('five-certificate')
    for i in range(4):
        A=np.empty(shape(4));B=np.empty_like(A)
        c=(0,1,1,2)[i]
        n,e,l=tight_gram(path/('L%d.npz'%i),4,c,A)
        v,h,p=gram_field(path/('L%d.npz'%i),4,c,B,verbose=False)
        print('agreement ordinary',i,fro(A-B),'split budget',e,flush=True)
        assert fro(A-B)<e+2.5*u*h
if __name__=='__main__':check()
