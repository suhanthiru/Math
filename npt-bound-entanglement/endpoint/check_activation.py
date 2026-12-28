"""Exact activation and seeded complex tests of the plane decompositions."""
import numpy as np
from numpy.linalg import norm, eigvalsh, eigh, qr
from itertools import product
from fractions import Fraction as F
rng=np.random.default_rng(77302)

def swap(d):
    return np.eye(d*d,dtype=np.int64).reshape(d,d,d,d).swapaxes(0,1).reshape(d*d,d*d)
def phi(d):
    return np.outer(np.eye(d,dtype=np.int64).ravel(),np.eye(d,dtype=np.int64).ravel())
def regroup(M,s,d):
    return M.reshape([s,s,d,d]*2).transpose(0,2,1,3,4,6,5,7).reshape((s*d)**2,-1)
def pt(A,m,n):
    return A.reshape(m,n,m,n).swapaxes(1,3).reshape(m*n,m*n)
def I(n):return np.eye(n,dtype=np.int64)
def R6(d): # six times unnormalized R_gamma at gamma=1/6
    return regroup(np.kron(6*I(4)-3*swap(2),I(d*d))+np.kron(swap(2),swap(d)),2,d)
def small(d):
    x=R6(d)
    assert np.array_equal(pt(x,2*d,2*d),regroup(np.kron(6*I(4)-3*phi(2),I(d*d))+np.kron(phi(2),phi(d)),2,d))
    return x

def exact():
    R=small(3)
    # Integer numerator scaled by 90, followed by 125/146.
    Y=73*I(81)
    k=np.array([i*9+j for i,j in product(range(6),repeat=2)])
    Y[np.ix_(k,k)]=15*R+3*I(36)
    assert np.array_equal(Y.reshape([9]*4).trace(axis1=1,axis2=3),657*I(9))
    assert np.array_equal(Y.reshape([9]*4).trace(axis1=0,axis2=2),657*I(9))
    assert np.array_equal(swap(9)@Y@swap(9),Y)
    s=F(125,146*90)
    assert s*657==F(25,4) and s*3>F(8,297)
    assert s*33>F(1,4) and s*153<F(9,4)
    print('padded scale',s,'marginal',s*657,'plane shift',s*3,'spectral endpoints',s*33,s*153)
    # Unnormalized local vectors in C^9 x C^3 x C^3 on the two sides.
    for r in [1,2]:
        B=2*I(9)-phi(3)
        if r==2:B=regroup(np.kron(B,B),3,3)
        A=np.zeros((9*3**r,2),np.int64);C=np.zeros_like(A)
        for a,j in product(range(2),range(3)):
            i=(3*a+j)*3**r+j*3**(r-1)
            A[i,a]=C[i+r-1,a]=1
        M=A@C.T
        assert np.array_equal(A.T@A,3*I(2)) and np.array_equal(C.T@C,3*I(2))
        D=M.reshape(9,3**r,9,3**r).transpose(0,2,1,3).reshape(81,-1)
        val=np.sum(D*(pt(Y,9,9)@D@B))
        assert val==-45*2**r
        print('opposite Werner copies',r,'rank 2, squared norm',np.sum(M*M),'value',s*F(int(val),2**r))
    assert np.array_equal(pt(R,6,6).reshape(2,3,2,3,2,3,2,3).transpose(0,2,1,3,4,6,5,7).reshape(36,36),
                          np.kron(6*I(4)-3*phi(2),I(9))+np.kron(phi(2),phi(3)))

def decomposition(d,V):
    # Change the basis in the last d-dimensional factor to
    # make the two-qubit vectors v_i orthogonal.
    H=np.kron(V.conj().T,I(2*d))
    M=H@pt(small(d),2*d,2*d)@H.conj().T/6
    X=(H@I(2*d).reshape(-1)).reshape(4,d)
    v,S,Wh=np.linalg.svd(X,full_matrices=True)
    W=Wh.conj().T
    Z=X@W
    O=np.kron(I(4),W.T)
    M=O@M@O.conj().T
    J=Z@Z.conj().T
    B=I(4)-J/2
    Y=np.zeros_like(M)
    errors=[]
    def ppt(R):
        errors.extend([min(eigvalsh(R)),min(eigvalsh(pt(R,2,2)))])
    r=round(np.count_nonzero(S>1.e-12))
    # The zero v_i's require no phases. Extend the displayed
    # block on active indices by B tensor I on their complement.
    for a in range(d):
        D=B/3+np.outer(Z[:,a],Z[:,a].conj())/6
        ppt(D)
        Y+=np.kron(D,np.diag(I(d)[a]))
    for h in product(range(3),repeat=r):
        u=np.zeros(d,complex)
        u[:r]=np.exp(2j*np.pi*np.array(h)/3)
        v=Z@u.conj()
        A=(2/3)*B+(np.outer(v,v.conj())-J)/6
        ppt(A)
        Y+=np.kron(A,np.outer(u,u.conj()))/3**r
    Y+=np.kron(2*B/3,np.diag(np.arange(d)>=r))
    return norm(Y-M),min(errors)
def tests():
    residual=[];mineig=[]
    for d in [2,3,4,6]:
        for i in range(18):
            V=rng.standard_normal((2*d,2))+1j*rng.standard_normal((2*d,2))
            if i<3:
                V=I(2*d)[:,[0,d]]+[0.,1.e-5,.01][i]*V
            V=qr(V,mode='reduced')[0]
            e,m=decomposition(d,V)
            residual.append(e);mineig.append(m)
    print('spectral and reconstruction controls',len(residual),'max error',max(residual),'least eigenvalue',min(mineig))
    assert max(residual)<1.e-10 and min(mineig)>-1.e-10
if __name__=='__main__':
    assert __debug__
    exact()
    tests()

def schmidt():
    for d in range(3,41):
        # Rank ceil(d/2) matrix for the four twirled sectors.
        u=np.zeros((2*d,(d+1)//2),dtype=np.int64)
        for j in range(d):u[(j%2)*d+j,j//2]=1
        W=u@u.T
        A=W.reshape(2,d,2,d)
        assert np.array_equal(A.trace(axis1=0,axis2=2),I(d))
        B=A.trace(axis1=1,axis2=3)
        p11=F(int(np.trace(W))**2,2*d)
        p01=F(int(np.sum(B*B)),d)-p11
        p00=int(np.sum(W*W))-p11-p01
        assert p11==F(d,2) and p01==F(d%2,2*d)
        assert p00==F(3*d,2)-d%2-p01
        a=F(2,3)
        assert 3*(d*d-1)-a*p00 >= (d-1)*(3-a*p01)>=0
    print('Schmidt twirl controls d=3...40 passed')
if __name__=='__main__':schmidt()

