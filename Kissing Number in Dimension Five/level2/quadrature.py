"""Compress low-dimensional sectors, keeping support on original points."""
from support import *
import time, sys
def basis(X,degree):
    # symmetric Chebyshev basis on the line or the triple
    k=X.shape[1]
    T=np.polynomial.chebyshev.chebvander((4*X+1)/3,degree).transpose(1,2,0)
    if k==1:return T[0].T
    assert k==3
    columns=[]
    for v in combinations_with_replacement(range(degree+1),3):
        if sum(v)>degree:continue
        columns.append(sum(T[0,i]*T[1,j]*T[2,k] for i,j,k in sorted(set(permutations(v)))))
    return np.array(columns).T

def thin(A,w,n,rng):
    if len(w)<=n:return np.arange(len(w)),w
    # Orthogonalize, then subsample with probabilities chosen for weighted least squares.
    v=np.sqrt(w)
    Q,R,_=la.qr(A*v[:,None],mode='economic',pivoting=True)
    r=int(np.sum(abs(R.diagonal())>abs(R[0,0])*3.e-13))
    Q=Q[:,:r]
    assert n>r
    lev=(Q*Q).sum(axis=1)
    priority=lev+np.sqrt(w)/np.sqrt(w).sum()*r*.15
    h=1.
    while np.minimum(1,h*priority).sum()<n:h*=1.5
    for _ in range(15):h*=n/np.minimum(1,h*priority).sum()
    p=np.minimum(1,h*priority)
    best=None
    for trial in range(5):
        ids=np.flatnonzero(rng.random(len(w))<p)
        b=v[ids]/np.sqrt(p[ids])
        Z=Q[ids]/np.sqrt(p[ids,None])
        y=Q.T@v
        # project onto affine cone, iteratively remove negative coordinates
        ok=np.ones(len(b),bool)
        for j in range(30):
            H=Z[ok]
            sol=la.solve(H.T@H,y-H.T@b[ok],assume_a='pos')
            u=b[ok]+H@sol
            if np.all(u>0):break
            ok[ok]=u>0
        else:continue
        ii=ids[ok];wt=u*b[ok]
        err=np.max(abs(A.T@w-A[ii].T@wt))/w.sum()
        score=err
        if best is None or score<best[0]:best=score,ii,wt
        if score<2.e-13:break
    if best is None:raise ArithmeticError('need more points')
    err,idx,w0=best
    print('thin',len(w),r,'to',len(idx),'max normalized error',err,'min weight',min(w0))
    return idx,w0

def compress(xs,w,d2=20,sizes=(190,4300,250),seed=51073):
    of=offsets(xs);ws=[w[:1]]
    rng=np.random.default_rng(seed)
    out=[xs[0]]
    for s,(X,a,b,m) in enumerate(zip(xs[1:],of[1:],of[2:],sizes),2):
        if s==4:idx=np.flatnonzero(np.sum(X==.5,axis=1)==5);Y=X[idx].min(axis=1)[:,None]
        else:idx=np.arange(len(X));Y=X
        B=basis(Y,d2)
        ids,v=thin(B,w[a:b][idx],m,rng)
        z=w[a:b].copy();z[idx]=0.;z[idx[ids]]=v
        out.append(X[z>0]);ws.append(z[z>0])
    return out,np.concatenate(ws)

if __name__=='__main__':
    xs,w=coalesce(*published())
    t=time.monotonic()
    xs,w=compress(xs,w,int(sys.argv[1]) if len(sys.argv)>1 else 20)
    print('reduced',list(map(len,xs)),cuts(xs)@w,'time',time.monotonic()-t)
    save(BASE/'scratch/small.npz',xs,w)
