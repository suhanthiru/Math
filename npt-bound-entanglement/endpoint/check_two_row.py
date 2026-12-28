"""Check the common-factor lift, spectral bounds and a full-support example."""
from check_bell import op,rand,adj,nform,J
from check_slice_kernels import trial,gram,minors
import numpy as np

def form(X,Y,r):
    return np.vdot(X,op(Y,r))

def basis(P,k):
    n=len(P)
    U=np.eye(2*n).reshape(2*n,n,2)
    X=U@adj(P)
    H=np.stack([op(Xi,k) for Xi in X])
    Z=X.reshape(len(X),-1).conj()@H.reshape(len(H),-1).T
    d,U=np.linalg.eigh(Z)
    assert min(d)>-1.e-9
    return np.sqrt(np.maximum(0,d))[:,None]*adj(U)

def metric(U,V,m):
    n=3**m
    T=np.kron(U,V)
    W=T.reshape(-1,n,n,4)
    return adj(T)@np.stack([op(t,m,True) for t in W]).reshape(T.shape)

def test(m):
    n=3**m
    h=27//n
    A=rand(3,27,2)/10
    C=rand(27,2)/10
    P=rand(h,2)/np.sqrt(2*h)
    V=rand(n,2)/np.sqrt(n)
    B=np.stack([C]+[np.kron(P,v[:,None]) for v in V.T])
    D=basis(P,3-m)
    U=np.stack([(D@X.reshape(h,n,2).transpose(0,2,1).reshape(h*2,n)).ravel() for X in A[1:]],axis=1)
    M=metric(U,V,m)
    X=[a@adj(b) for a in A[1:] for b in B[1:]]
    Q=np.array([[form(x,y,3) for y in X] for x in X])
    err=np.max(abs(Q-M.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)))
    assert err<1.e-9
    W=A.reshape(81,2)@adj(B.reshape(81,2))
    H=[A[i]@adj(B[j]) for i,j in [(1,0),(2,0),(0,1),(0,2)]]
    z=2*form(W,W,4).real-sum(form(x,x,3).real for x in H)
    assert z>=-1.e-9
    if not m:return err,z,0.
    N=metric(np.linalg.qr(U)[0],np.linalg.qr(V)[0],m)
    T=N.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
    assert np.linalg.eigvalsh(N)[0]>=2.**(-m)-1.e-9 and np.linalg.norm(T,2)<=1.+1.e-9
    p=np.sqrt(np.sort(np.linalg.eigvals(N@J@N.conj()@J).real))
    H=nform(N)[2]
    assert max(abs(p-np.linalg.eigvalsh(H)))<1.e-8
    assert .5*p.sum()-p[0]<=1+1.e-8 and p[1]<=3*p[0]+1.e-8
    return err,z,p[1]/p[0]

def example():
    e=np.eye(3,dtype=complex)
    u=e[:,:2]
    r=e[:,1:]
    t=np.eye(9,dtype=complex)
    z=np.eye(3).reshape(9,1)
    w=np.roll(np.eye(3),1,axis=1).reshape(9,1)
    a=np.kron(e[:,2:],t[:,:2])
    U=np.kron(u,z)
    A=np.stack([U,a,np.kron(r,w)])
    B=np.stack([a,U,np.kron(u,w)])
    X=A.reshape(81,2)
    Y=B.reshape(81,2)
    for G in (X,Y):
        for site in range(4):
            assert np.linalg.matrix_rank(np.moveaxis(G.reshape(3,3,3,3,2),site,0).reshape(3,54))==3
    assert not np.array_equal(X@adj(Y),Y@adj(X))
    Z=gram(np.stack([A[0]@adj(b) for b in B]),3)
    assert np.array_equal(Z,np.diag([Z[0,0],0,0])) and Z[0,0]>0
    v,g,d,h=trial(X,Y,0)
    assert v>0 and 0<g<210 and d>0 and h>0
    print('integer example 16q',v,'grid singular',g,'64D',d,'8K(e0)',Z.diagonal())

if __name__=='__main__':
    example()
    for m in (0,1,2):
        T=np.array([test(m) for j in range(24)])
        print('m',m,'trials',len(T),'max error',max(T[:,0]),'least slack',min(T[:,1]),'max ratio',max(T[:,2]))
    print('passed')
