"""Invertible transformations of the Tomar PSD blocks for the sampled solver."""
import numpy as np
from model import Block,SQ,Kernel, offsets

def transform_matrix(b,L):
    """Build T with svec(L M L^T) = T svec(M)."""
    q=L[b.i[:,None],b.i[None,:]]*L[b.j[:,None],b.j[None,:]]
    ix=b.i!=b.j
    q[:,ix]+=L[b.i[:,None],b.j[None,ix]]*L[b.j[:,None],b.i[None,ix]]
    return q * (b.scale[:,None]/b.scale[None,:])

def calibration(K, X=None,w=None,N=43):
    # Reference lengths from 43 singleton features and 903 pair features.
    # Within each subset only. Radial measure has support strictly inside the interval.
    t=-0.25+0.75*np.cos((np.arange(96)+0.5)*np.pi/96)
    if X is None:X=np.empty(0);w=np.empty(0)
    t0=np.r_[t,np.ravel(X)]
    v=np.r_[np.full(96,1/96),w]
    v=v*(N*(N-1)/2/v.sum())
    u=K.rows(1,np.zeros((1,0)))[0]
    M=v@K.rows(2,t0[:,None])
    mats=[]
    for b in K.blocks:
        j=sum(q[0]<2 for q in b.basis)
        R=b.mat(M)
        R[:j,:]=R[:,:j]=0
        if j:R[j-1,j-1]=N*b.mat(u)[j-1,j-1]
        if j==2:R[0,0]=1
        asc=1/np.sqrt(np.diag(R))
        S=R*asc[:,None]*asc
        r=np.linalg.cholesky(S)
        L=np.linalg.solve(r,np.diag(asc))
        mats.append(L)
    return mats

def whiten(K,L,xs,w,mode='base'):
    if mode=='base':return L
    u=K.moment(xs,w)
    out=[]
    for b,W in zip(K.blocks,L):
        R=W@b.mat(u)@W.T
        d,U=np.linalg.eigh(R)
        pre=(1/np.sqrt(np.abs(d)+float(mode)))[:,None]*U.T@W
        out.append(pre)
    return out

def equilibrate(K,xs,w,mode='base',N=43):
    a=w[1:1+len(xs[1])]
    return whiten(K,calibration(K,xs[1],a/a.sum()*4,N),xs,w,mode)

def scaled_u(K,L,u):
    v=u.copy()
    for b,D in zip(K.blocks,L):v[b.sl]=b.vec(D@b.mat(u)@D.T)
    return v
def basis_to_orig(K,L,y):
    v=y.copy()
    for b,D in zip(K.blocks,L):v[b.sl]=b.vec(D.T@b.mat(y)@D)
    return v
def select(xs,w,sizes):
    """Keep largest weights in each sector and renormalize to previous totals."""
    if sizes is None:return xs,w
    out=[]; wt=[]
    of=offsets(xs)
    for X,a,b,r in zip(xs,of,of[1:],[1]+sizes):
        v=w[a:b]
        idx=np.sort(np.argsort(-v)[:r])
        out.append(X[idx]);wt.append(v[idx]*(v.sum()/v[idx].sum()))
    return out,np.concatenate(wt)

def make_sdp(K,xs,w,L,dtype,extra,threads=4,storage=None):
    """Rows svec of congruent moment entries plus extra scalar columns."""
    m=sum(map(len,xs))
    n=K.n+extra.shape[1]
    A=np.empty((m,n),dtype=dtype) if storage is None else storage
    speed=getattr(storage,'fast_basis',False)
    if speed:
        from premult import Congruence
        C=Congruence(K,L,storage)
    else:T=[transform_matrix(b,l).T.copy() for b,l in zip(K.blocks,L)]
    for k,sl,Z in K.panels(xs,threads):
        target=A[sl] if storage is None else np.empty((len(Z),n),dtype=dtype)
        if speed:C(Z,target)
        else:
            for b,t in zip(K.blocks,T):target[:,b.sl]=Z[:,b.sl]@t
        target[:,K.n:]=extra[sl]
        if storage is not None:storage.put(sl,target)
        if storage is not None and (sl.stop//5000>sl.start//5000 or sl.stop==m):
            print('assembled',sl.stop,'of',m,flush=True)
    e=np.zeros(n)
    e[0]=1
    e=scaled_u(K,L,e)
    return A,e
