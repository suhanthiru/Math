"""Grid search for arbitrary edge multipliers. This is a numerical generator.
The exact checker validates each atomic slice separately.
"""
from support import *
from localize import legs
import sys,math
def tri(x,y,z,D):
    return D**3+2*x*y*z-D*(x*x+y*y+z*z)
def valid(Y,D):
    q=np.all((Y>=-D)&(Y<=D//2),axis=1)
    if Y.shape[1]==1:return q
    a,b,c=Y[:,:3].T
    if Y.shape[1]==3:return q&(tri(a,b,c,D)>=0)
    d,e,f=Y[:,3:].T
    q&=(tri(a,b,d,D)>=0)&(tri(a,c,e,D)>=0)&(tri(b,c,f,D)>=0)&(tri(d,e,f,D)>=0)
    delta=D**4-D*D*(a*a+b*b+c*c+d*d+e*e+f*f)
    delta+=2*D*(a*b*d+a*c*e+b*c*f+d*e*f)
    x=a*f;y=b*e;z=c*d
    delta+=(x-y-z)**2-4*y*z
    return q&(delta>=0)
def nearest(X,D):
    assert 4<=D<=4096 and D&(D-1)==0
    Y=np.rint(D*X).astype(np.int64)
    need=np.flatnonzero(~valid(Y,D))
    init=len(need)
    if not init:return Y/D
    for depth in [1,2]:
        if not len(need):break
        # Try the closest feasible choice within one, then two, steps.
        A=X[need]*D
        T=Y[need]
        best=np.full(len(need),1.e9)
        mask=np.repeat(True,len(need))
        from itertools import combinations,product
        for S in combinations(range(T.shape[1]),depth):
            for sign in product([-1,1],repeat=depth):
                B=T.copy()
                B[:,S]+=np.array(sign)
                err=((B-A)**2).sum(axis=1)
                take=valid(B,D)&(err<best)
                Y[need[take]]=B[take]
                best[take]=err[take]
                mask[take]=False
        need=need[mask]
    print('grid D',D,'width',X.shape[1],'adjusted',init,'radial repairs',len(need))
    for k in range(1,20):
        if not len(need):break
        Y[need]=np.rint((D-k)*X[need])
        need=need[~valid(Y[need],D)]
    if not valid(Y,D).all():raise ArithmeticError('grid projection')
    return Y/D
def grid(xs,w,D,expand):
    out=[xs[0]]+[nearest(X,D) for X in xs[1:]]
    if expand:
        # Add each edge value as a pair, and an admissible triangle with
        # marked t and opposite signs for additional diagonal coverage.
        xx=np.arange(-D,D//2+1)/D
        zz=np.floor(D*np.sqrt((1.-xx)/2))/D
        zz=np.minimum(zz,.5)
        tr=np.stack((xx,zz,-zz),1)
        assert valid(np.rint(tr*D).astype(np.int64),D).all()
        p,q,r,s,t=offsets(xs)
        out[1]=np.vstack((out[1],xx[:,None]))
        out[2]=np.vstack((out[2],tr))
        w=np.r_[w[:r],np.full(len(xx),.002),w[r:s],np.full(len(xx),.02),w[s:]]
    return coalesce(out,w,dec=10)
def columns(xs,w,N=0):
    """Univariate arbitrary nonnegative weights. N=0 denotes free size."""
    t=np.unique(np.concatenate([x.ravel() for x in xs[2:]]))
    M=len(w)
    A=np.zeros((M,len(t)))
    diag=np.zeros(len(t))
    for k in ([4] if N else [3,4]):
        i=np.arange(M-len(xs[3]),M) if k==4 else np.arange(len(xs[0])+len(xs[1]),M-len(xs[3]))
        for x,U,r in legs(xs,k):
            j=t.searchsorted(x)
            diff=[u-v for u,v in U]
            b=sum(z*z for z in diff)
            a=0 if k==3 else 2*diff[0]*diff[1]
            if N:b/=N-3
            if N or k==3:
                A[i,j]+=b
                diag+=np.bincount(j,b*w[i],minlength=len(t))
            if k==4:A[i,j]+=a
    keep=(A!=0.).any(axis=0)
    bad=keep&(A.max(axis=0)<=0)
    print('distinct',len(t),'nonzero',sum(keep),'negative-only',sum(bad),t[bad][:8])
    if bad.any():raise ValueError('no positive sample for some root angles')
    # Also control cancellation in the off-diagonal-only part of each
    # initial bin, especially for near-antipodal pairs.
    den=np.maximum.reduce([diag,abs(w@A),.04*(w@abs(A)),np.full(len(t),.05)])
    print('bins initially failing',sum(w@A<0),'min scaled',min((w@A)/den))
    return A[:,keep]/den[keep],t[keep]
def main():
    name,out,D=sys.argv[1:4]
    xs,w=grid(*load(BASE/'scratch'/(name+'.npz')),int(D),True)
    print('new lengths',list(map(len,xs)))
    save(BASE/'scratch'/(out+'.npz'),xs,w)
    A,t=columns(xs,w)
    H=(1-2*t)*t**4*(3+4*t)**2
    print('original cut',w@cuts(xs))
    try:columns([np.empty((0,0)),np.empty((0,1)),np.empty((0,3)),xs[-1]],w[-len(xs[-1]):],43)
    except ValueError as exc:print('fixed size:',exc)
if __name__=='__main__':main()
