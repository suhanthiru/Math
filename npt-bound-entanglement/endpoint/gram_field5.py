"""Form the symmetric coefficient field of an arbitrary family of Gram tests.

Coefficients here are normalized Hilbert-Schmidt coordinates, one entry
per ordered placement of each physical tuple. The field represents the
average under site permutations (and under stabilizers at a fixed label).
"""
from poly_cross5 import *
from pathlib import Path
from scipy.sparse import csr_matrix
from itertools import groupby
from math import sqrt
from functools import lru_cache
import sys

def parse(x):
    t=tuple(map(int,x))
    assert len(t)==14
    return tuple(t[3*i:3*i+3] for i in range(4))+(t[-2:],)
def mat(z,a):
    d=z[a+'d'];ix=z[a+'i'];p=z[a+'p'];s=tuple(map(int,z[a+'s']))
    assert len(s)==2 and min(s)>0 and len(p)==1+s[0]
    assert d.dtype==np.float64 and ix.dtype==p.dtype==np.int32
    assert p[0]==0 and p[-1]==len(ix)==len(d) and np.min(np.diff(p))>=0
    assert not len(ix) or (min(ix)>=0 and max(ix)<s[1])
    M=csr_matrix((d,ix,p),shape=s)
    assert M.has_canonical_format and np.isfinite(d).all()
    return M
def labels(L):
    return [(l,len(list(g))) for l,g in groupby(L[:-1])]
def orbit_size(L):return 24//prod(factorial(j) for _,j in labels(L))
def dd(L):return prod(dim(x) for x in L)
@lru_cache(maxsize=32)
def inner_groups(m,k):
    # Local row x column -> orbit of pairs (row_i,column_i) under S_k.
    d=m**k
    t=np.arange(d,dtype='i4')
    r=[]
    for j in range(k):
        v=(t//m**(k-1-j))%m
        r.append(v[:,None]*m+v)
    a=np.zeros((d,d),dtype=np.int32)
    for i in range(k-1):
        for j in range(k-1,i,-1):
            r[j-1],r[j]=np.minimum(r[j-1],r[j]),np.maximum(r[j-1],r[j])
    for i,w in enumerate(r):a+=choose(m*m)[i,w]
    return a
@lru_cache(maxsize=3)
def index_map(groups):
    # Number the coefficient classes of four physical axis pairs.
    T=np.zeros((1,1),dtype='i4')
    for m,k in groups:
        d=m**k
        r=comb(m*m+k-1,k)
        T=(r*T[:,None,:,None]+inner_groups(m,k)[None,:,None,:]).reshape(len(T)*d,-1)
    h=T.ravel().astype(np.intp)
    freq=np.bincount(h)
    assert freq.min()>0 and freq.max()<=24
    return h,freq

def local_index(L,A):
    # Match the class count to the global sorted monomial index.
    z=[];r=[]
    for l,j in labels(L):
        m=len(A.groups[l])
        v=np.array(list(multisets(range(m*m),j)),dtype='i4')
        n=len(v)
        k=sum(choose(m*m)[i,v[:,i]] for i in range(j))
        w=np.empty_like(v);w[k]=v+A.ranges[l].start
        z.append(w);r.append(n)
    v=[]
    for i,(l,j) in enumerate(labels(L)):
        w=z[i].T
        shp=tuple(n if h==i else 1 for h,n in enumerate(r))
        v.extend([u.reshape(shp) for u in w])
    ans=rank4(*v,A.n)
    return ans.ravel()
def sizes(L,A):return tuple((len(A.groups[l]),j) for l,j in labels(L))
def pairgram(X,chunk=12):
    k=X.shape[1]
    if k<=chunk:return X@X.T
    j=k//2
    return pairgram(X[:,:j],chunk)+pairgram(X[:,j:],chunk)
def kernels(z,a,n):
    R=z[a+'r'];p=0
    X=np.zeros((n,n))
    pow2=0.;clip=0;rank=0
    for j,(b,r) in enumerate(R):
        b=int(b);r=int(r)
        assert b>0 and r>0
        K=z[a+'g%d'%j]
        assert K.ndim==2 and K.shape[1]<=5000
        assert K.shape[0]==r and K.dtype==np.float64 and np.all(np.isfinite(K))
        assert abs(K).max(initial=0)<1.e6
        H=-pairgram(K)
        for t in range(b):
            X[p:p+r,p:p+r]=H
            p+=r
        pow2+=b*np.sum(K*K)**2
        rank+=b*K.shape[1]
        clip=max(clip,K.shape[1])
    assert p==n
    return X,sqrt(pow2),rank,clip
def one_block(V,H,L,A,B,buf):
    ix,l=index_map(sizes(L,A))
    ids=local_index(L,A)
    assert len(ids)==len(l)
    d=isqrt(len(ix));m=len(B.groups[L[-1]])
    assert V.shape==(d*m,len(H)) and len(ix)==d*d
    sl=B.ranges[L[-1]]
    # Columns with one qubit index. Average by the stabilizer, with
    # the same order of all four ket/bra pairs on both axes.
    Z=np.empty((len(l),m*m))
    for j in range(m):
        X=V[j::m]@H
        T=V@np.ascontiguousarray(X.T)
        for i in range(m):
            w=np.bincount(ix,weights=T[i::m].ravel(),minlength=len(l))
            Z[:,i*m+j]=w/l
        del T
    buf[ids,sl]=Z
    return float(np.sum(l[:,None]*Z**2))
def gram_field(file,r,c,buf,verbose=False):
    A=model(3,r,c);B=model(2,r,c)
    N=0.;raw=0.;peak=[0]*4;weighted=0.;err=0.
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
            assert max(V.shape)<=50000 and abs(V.data).max(initial=0)<1.e6
            H,pow2,rank,m=kernels(z,a,V.shape[1])
            n=sqrt(float(np.sum(H**2)))
            w=int(max(np.diff(V.indptr)))
            U=abs(V)
            beta=sqrt(float(U.sum(0).max())*float(U.sum(1).max()))
            peak=list(map(max,peak,[w,beta,m,rank]))
            orb=orbit_size(L)
            N+=orb*one_block(V,H,L,A,B,buf)
            raw+=orb*n*n
            weighted+=orb*pow2*pow2
            err+=orb*(((2*w+32)*n+(16+max(m,1).bit_length())*pow2)*beta**2)**2
            if verbose and (i%80==0 or len(V.indptr)>12000):
                print(i,V.shape,'nnz',V.nnz,'norm',round(sqrt(N),4),'sec',round(perf_counter()-start,2),flush=True)
            del H,V
    print('Gram',file,'HS',sqrt(N),'H',sqrt(raw),'pow',sqrt(weighted),'peaks',peak,'round cost',sqrt(err),'sec',round(perf_counter()-start,3),flush=True)
    return sqrt(N),sqrt(err),peak

def one(file,r,c,folder=Path('work'),verbose=True):
    P=folder/'polybuf1.flat'
    S=folder/'polybuf2.flat'
    A=np.memmap(P,mode='w+',shape=shape(r),dtype=np.float64)
    gram_field(file,r,c,A,verbose)
    if c:
        B=np.memmap(S,mode='w+',shape=shape(r),dtype=np.float64)
        tr4(A,B,crossing(3,r,c),crossing(2,r,c),verbose=verbose)
        B.flush()
    else:A.flush()
if __name__=='__main__':
    one(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
