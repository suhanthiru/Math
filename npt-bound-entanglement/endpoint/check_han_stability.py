"""Finite controls for han-stability.md. Requires Python 3 and NumPy."""
from itertools import product
from math import prod
import numpy as np
import check_sharp_margin as m
from check_sharp_margin import normsq,eq,ge,z,iso,exact
from check_uniform_stability import test
def norms(C):
    p=normsq(C)
    l=np.linalg.svd(C,compute_uv=False).sum()**2
    return p,l
def H(C,dims):
    p,l=norms(C)
    X=C.reshape(dims*2)
    return (len(dims)-1)*p+l-sum(normsq(X.trace(axis1=i,axis2=i+len(dims))) for i in range(len(dims)))
def qc(C,dims):
    d,*rest=dims
    N=prod(rest)
    X=C.reshape(d,N,d,N).transpose(0,2,1,3)
    T=X.trace(axis1=0,axis2=1)
    D=T/np.linalg.norm(T) if T.any() else np.eye(N)/np.sqrt(N)
    V=np.einsum('ijab,ab->ij',X,D.conj())
    M=(V+V.conj().T)/2
    U=X-np.einsum('ij,ab->ijab',M,D)
    eq(U.trace(axis1=0,axis2=1),np.zeros_like(D))
    g=H(C,dims)
    ge(g,0.)
    eta=norms(C)[1]-normsq(T)
    B=loss=0.
    for i,j in product(range(d),repeat=2):
        Y=X[i,j]
        p,l=norms(Y)
        eta-=l-p
        B+=H(Y,tuple(rest))
        if i==j:loss+=np.sqrt(p)
    eq(g,eta+B)
    L=loss*loss-normsq(T)
    ge(eta,L)
    ge(L,sum(np.linalg.norm(U[i,i]) for i in range(d))**2)
    if d==3 and all(t==3 for t in rest):
        p,F=normsq(C),test(C,len(dims))[0]
        ge(72*g,p*F)
    # Verify the variance computation in real and imaginary coordinates.
    Z=U.reshape(d,d,-1)
    P=(Z+Z.conj().transpose(1,0,2))/2
    Q=(Z-Z.conj().transpose(1,0,2))/(2j)
    eq(normsq(P)+normsq(Q),normsq(U))
    for v in [z(d) for _ in range(3)]:
        comp=np.einsum('i,ijk,j->k',v.conj(),Z,v)
        for w,G in ((comp.real,P),(comp.imag,Q)):
            eq(w,np.einsum('i,ijk,j->k',v.conj(),G,v))
def gauss():
    # Exact exponential moments through degree 4 on an integer spectrum.
    from math import factorial
    for a in ((1,-1),(2,-3,1),(3,2,1,-6),(7,-2,-3,5,-7)):
        assert sum(a)==0
        def moment(k):
            return factorial(k)*sum(prod(t**j for t,j in zip(a,J)) for J in product(range(k+1),repeat=len(a)) if sum(J)==k)
        v=sum(t**2 for t in a)
        assert moment(2)==v
        assert moment(4)==3*v*v+6*sum(t**4 for t in a)<=9*v*v
if __name__=='__main__':
    assert __debug__
    gauss()
    print('integer moment controls passed')
    k=0
    for dims in ((2,2),(3,3),(3,3,3),(6,2,3),(8,5),(12,2),(18,2),(3,2,3,2)):
        N=prod(dims)
        for r in (1,2,3,N):
            for kind in range(3):
                A=z(N,r)
                B=z(N,r) if kind==0 else A if kind==1 else A*np.exp(1j*np.arange(r))
                C=A@B.conj().T
                qc(C/np.linalg.norm(C),dims)
                k+=1
    print('inputs',k,'maximum discrepancy or negative slack',m.worst)
    assert m.worst<1.e-10
    print('passed')
