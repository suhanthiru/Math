"""Slot changes for a symmetric fourth tensor, exact modulo a small prime.
One index can be special (a three-row qutrit label at chart zero).
"""
from phys_q5 import *
from math import comb
d0=((3,2,0),(4,1,0))
d1=((2,2,1),(3,1,1))
def nreg(m):return comb(40+m,m)
def nall(m):return nreg(m)+(61*nreg(m-1) if m else 0)
@cache
def ctable(m):
    return np.array([[comb(x+j,j+1) for x in range(103)] for j in range(m)],dtype='i4')
def rank_sorted(x):
    n=len(x)
    return sum(t[h] for t,h in zip(ctable(n),x))
def rank_in(x):
    n=len(x)
    k=rank_sorted(x[:-1])
    return k+np.where(x[-1]<41,ctable(n)[-1,x[-1]],nreg(n)+(x[-1]-41)*nreg(n-1))
@cache
def rows_in(m,reg=False):
    if m==0:return np.empty((0,1),'i4')
    A=[]
    B=rows_in(m-1,True)
    for i in range(41):
        n=comb(i+m-1,m-1)
        A.append(np.vstack([B[:,:n],np.full(n,i,'i4')]))
    if not reg:
        for i in range(41,102):
            A.append(np.vstack([B,np.full(B.shape[1],i,'i4')]))
    X=np.hstack(A)
    assert np.array_equal(rank_in(X),np.arange(X.shape[1]))
    return X
@cache
def mappings(b,special):
    T=rows_in(b)
    if special:
        T=T[:,nreg(b):]
        n=41
    else:
        T=T[:,:nreg(b)]
        n=102
    D=np.empty((b+1,n,T.shape[1]),'i4')
    D[:b]=T[:,None,:]
    D[b]=np.arange(n)[:,None]
    I=rank_in(np.sort(D,axis=0))
    assert I.min()>=0 and I.max()<nall(b+1)
    return I
@cache
def inputs():
    A=model(3,5)
    a=np.concatenate([np.r_[A.ranges[t]] for t in d0+d1])
    assert len(a)==102
    return a
def convert(u,i,p,verbose=False):
    _,_,M,h=localchange(i)
    M=M[:,inputs()]
    assert int(abs(M).sum(axis=1).max())*p<2**62
    n=len(M)
    t=perf_counter()
    X=u.reshape(-1,1)%p
    for a in range(1,5):
        b=4-a
        Y=np.empty((nall(b),comb(n+a-1,a)),dtype='i8')
        j=0
        for s in range(1+int(b>0)):
            G=mappings(b,s)
            U=sp.csr_matrix(M[:,:len(G)])
            m=X.shape[1]
            size=max(1,2800000//(m*max(len(U.indptr),len(G))))
            for f in range(0,G.shape[1],size):
                I=G[:,f:f+size]
                z=I.shape[1]
                V=X[I].reshape(len(G),z*m)
                P=(U@V).reshape(n,z,m)
                h=0
                for y in range(n):
                    w=comb(y+a-1,a-1)
                    Y[j:j+z,h:h+w]=P[y,:,:w]
                    h+=w
                assert h==Y.shape[1]
                j+=z
                del P,V
        assert j==len(Y)
        Y%=p
        X=Y
        if verbose:print('transform',i,a,X.shape,'time',round(perf_counter()-t,3),flush=True)
    return X.ravel()
@cache
def targetidx(i,L):
    I,_=allcolors(i,L)
    A=model(3,5,cc(i))
    D=dx(L,i)
    T=np.unravel_index(I,D)
    X=np.stack([A.ranges[l].start+v[:,None]*d+v[None,:] for l,v,d in zip(L,T,D)]).astype('i4')
    return rank_sorted(np.sort(X,axis=0))
def failures(Y,i,p,quit=False):
    if i==5:
        if np.any(Y):yield i,None,None,np.count_nonzero(Y)
        return
    for L in chartsP(i):
        I,T=allcolors(i,L)
        if not T:continue
        X=Y[targetidx(i,L)]
        for l,H in T:
            assert H.shape[1]*p*p<2**62
            B=H.copy();B.data%=p
            Z=(B@((B@X)%p).T)%p
            if np.any(Z):
                yield i,L,l,np.argwhere(Z)
                if quit:return
