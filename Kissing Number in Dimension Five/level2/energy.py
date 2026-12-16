"""Numerical blocks for squared norms of the complete harmonic sums.
Tests both free-cardinality and induced fixed-size measures.
"""
from globalcuts import *
from atoms import offsets
def energies(P,k,N):
    # P = normalized spherical harmonic kernel on each edge.
    B=2*(1+P)
    if N:
        R=P.sum(axis=1)[:,None]-P-P[:,::-1]
        return conditional(P,N),B+.5*(N-2)*R,B
    if k==2:return B,B,B
    Z=np.zeros_like(P)
    if k==3:
        R=P.sum(axis=1)[:,None]-P
        return 1+2*R,R,Z
    return 2*P[:,::-1],Z,Z

def blocks(xs,w,N,total,start,maxk=None):
    # The Gram matrix on f(t) sum_z Phi_k(z), g(t) [Phi_k(x)+Phi_k(y)].
    # Keep all nonconstant terms of total degree <= total.
    if maxk is None:maxk=total
    n=sum(map(len,xs));assert n==len(w)
    os=offsets(xs)
    items=[];gen=[]
    for k in range(4 if N else 2,5):
        X=xs[k-1]
        gen.append(gegen(X,maxk))
        next(gen[-1])
        items.append((k,X,slice(os[k-1],os[k])))
    mats=[];bs=[];meta=[]
    for ell in range(1,min(maxk,total)+1):
        data=[energies(next(G),k,N) for G,(k,x,sl) in zip(gen,items)]
        for kind,r in types(total-ell):
            if r<0:continue
            d=r+1
            b=Block(('energy',ell,kind),list(range(2*d)),start)
            A=np.zeros((n,b.size))
            D1=np.zeros((d,d));D2=D1.copy()
            for (k,X,sl),(V,J,T) in zip(items,data):
                F=np.broadcast_to(weight(X,kind),X.shape)
                P=chebvander((4*X+1)/3,r)
                H=(b.i>=d).astype(int)+(b.j>=d)
                I=b.i%d;K=b.j%d
                for i in range(X.shape[1]):
                    R=P[:,i]
                    Z=np.stack([V[:,i],J[:,i],T[:,i]])
                    A[sl]+=(F[:,i,None]*R[:,I]*R[:,K]*Z[H].T)*b.scale
                    if k==2 or N:
                        D1+=R.T@(((N or 43)*w[sl]*F[:,i])[:,None]*R)
                        D2+=R.T@((w[sl]*F[:,i]*T[:,i])[:,None]*R)
            L=np.zeros((2*d,2*d))
            for i,D in [(0,D1),(d,D2)]:
                L[i:i+d,i:i+d]=np.linalg.inv(np.linalg.cholesky(D+np.eye(d)*1.e-9*np.trace(D)))
            mats.append(A@transform_matrix(b,L).T)
            bs.append(b);meta.append(((ell,kind,r),L))
            start=b.end
    return np.column_stack(mats),bs,meta

def dummy(X):return [np.empty((0,n)) for n in [0,1,3]]+[X]
def control():
    from fixed import project
    rng=np.random.default_rng(674366)
    X=rng.uniform(-.4,.4,(250,6))
    w=rng.uniform(.2,3.,len(X))
    a,v=project(X,w,N=43,merge=False)
    u=v[-len(X):]
    b1=blocks(a,v,0,9,0)
    b2=blocks(dummy(X),u,43,9,0)
    A,B,T=b1;C,D,S=b2
    p=v@A;q=u@C/math.comb(41,2)
    err=[]
    for b,d,(_,L),(_,M) in zip(B,D,T,S):
        W=np.linalg.inv(L)
        Z=np.linalg.inv(M)
        x=W@b.mat(p)@W.T;y=Z@d.mat(q)@Z.T
        err.append(abs(x-y).max()/max(1.,abs(x).max()))
    print('size-43 induced vs free energy blocks',len(B),A.shape[1],max(err))
    assert max(err)<1.e-10
    # Compare against direct sums on an actual ten-point configuration.
    from itertools import combinations
    Y=np.vstack([np.eye(5),-np.eye(5)])
    Y=Y@Y.T
    X=np.array([[Y[i,j] for i,j in combinations(s,2)] for s in combinations(range(10),4)])
    v=np.ones(len(X))
    A,B,T=blocks(dummy(X),v,10,9,0)
    p=v@A/math.comb(8,2)
    scale=0.
    for b,((k,h,r),L) in zip(B,T):
        P=list(gegen(Y,k))[-1]
        want=0.
        for i,j in combinations(range(10),2):
            t=Y[i,j]
            G=np.array([[P.sum(),P[[i,j]].sum()],[P[[i,j]].sum(),2*(1.+P[i,j])]])
            v=chebvander((4*t+1)/3,r).ravel()
            want+=np.kron(G,np.outer(v,v))*weight(t,h)
        I=np.linalg.inv(L)
        scale=max(scale,abs(I@b.mat(p)@I.T-want).max())
    print('direct antipodal code comparison',scale)
    assert scale<1.e-6
if __name__=='__main__':control()
