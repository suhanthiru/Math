"""A PSD formulation containing *all* nonnegative edge multipliers of degree <= d.
Each svec column uses its own coefficient, with common localizer blocks at sizes 3,4.
"""
from condition import *
from atoms import *
from support import load
from ipm import Cone
from numpy.polynomial.chebyshev import chebvander
from localize import legs,weight

def types(d):
    return ((1,d//2),(2,d//2)) if d%2 else ((0,d//2),(3,d//2-1))

def append_blocks(K,xs,w,d=7,scalar=False):
    blocks=[]
    extra=[]
    col=K.n
    meta=[]
    f=offsets(xs)
    for kind,r in types(d):
        if r<0:continue
        b=Block(('edge',kind),list(range(r+1)),col)
        blocks.append(b)
        classes=np.zeros((len(w),b.size))
        for s in (3,4):
            sl=slice(f[s-1],f[s])
            for t,U,_ in legs(xs,s):
                diff=(s-2)*weight(t,kind)*(U[0][0]-U[0][1])*(U[-1][0]-U[-1][1])
                v=chebvander((4*t+1)/3,r)
                classes[sl]+=diff[:,None]*v[:,b.i]*v[:,b.j]*b.scale
        # Normalize using the three-site part. Use the full column count only in b.mat.
        ref=np.zeros(b.end);sl=slice(f[2],f[3])
        ref[b.sl]=w[sl]@classes[sl]
        P=b.mat(ref)
        C=np.linalg.cholesky(P+np.eye(r+1)*(1e-8*np.trace(P)))
        L=np.linalg.inv(C)
        T=transform_matrix(b,L)
        extra.append(classes@T.T)
        col=b.end
        meta.append((kind,L))
    if scalar:extra.append(cuts(xs)[:,None]/100)
    return np.column_stack(extra),blocks,meta

def extract(y,blocks,meta):
    return [(k,L.T@b.mat(y)@L) for b,(k,L) in zip(blocks,meta)]
def function(mats):
    def h(t):
        out=np.zeros_like(t)
        for k,M in mats:
            T=chebvander((4*t+1)/3,len(M)-1)
            out+=weight(t,k)*np.einsum('ij,ij->i',T@M,T)
        return out
    return h
def check(K,xs,w,d):
    A,bk,data=append_blocks(K,xs,w,d)
    y=np.zeros(K.n+A.shape[1])
    for b in bk:
        X=np.random.default_rng(b.end).normal(size=(b.dim,b.dim))
        y[b.sl]=b.vec(X@X.T)
    h=function(extract(y,bk,data))
    assert np.allclose(A@y[K.n:],cuts(xs,h),rtol=1e-9,atol=1e-11)
    if d>=7 and d%2:
        from numpy.polynomial import Polynomial, Chebyshev
        for coeff in ((0,0,3,4),(0,2,8,7)):
            b=bk[1]
            M=data[1][1]
            s=Polynomial(coeff)(Polynomial([-.25,.75])).convert(kind=Chebyshev)
            v=np.linalg.solve(M.T,np.pad(s.coef,(0,b.dim-len(s.coef))))
            y[:]=0
            y[b.sl]=b.vec(np.outer(v,v))
            h=function(extract(y,bk,data))
            expected=cuts(xs,lambda t:(1-2*t)*Polynomial(coeff)(t)**2)
            a=A@y[K.n:]
            print('embedded',coeff,'degree',d,'max error',abs(a-expected).max(),'score',w@a)
            assert np.allclose(a,expected,rtol=1e-9,atol=1e-11)
    v=np.r_[np.zeros(K.n),w@A]
    print('generalized minimum',[(b.lam,np.linalg.eigvalsh(b.mat(v))[0]) for b in bk])
if __name__=='__main__':
    K=Kernel(14,20)
    xs,w=load(BASE/'scratch/small.npz')
    for d in (6,7,11,18):check(K,xs,w,d)
