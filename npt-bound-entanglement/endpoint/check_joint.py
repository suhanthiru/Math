"""Numerical identities for joint-floor.md. No optimizer or negative inputs needed."""
from check_adaptive import frame,z,q,norm2,vals
import numpy as np

def cross(X,Y,dims):
    return ((q(X+Y,dims,.5)-q(X-Y,dims,.5))
             -1j*(q(X+1j*Y,dims,.5)-q(X-1j*Y,dims,.5)))/4
def kronall(seq):
    X=np.ones((1,1))
    for Y in seq:X=np.kron(X,Y)
    return X
def example(n,j):
    m=3**n
    if j==0:
        A=frame(m)
        B=frame(m)
        return (A*np.array([.8,.6]))@B.conj().T,0.021,False
    if j==1:
        # A traceless two-level matrix times traceless units is an eigenmatrix.
        U=[frame(3) for _ in range(n)]
        L=[np.outer(F[:,0],F[:,1].conj()) for F in U]
        L[0]=U[0]@np.diag([1.,-1.])@U[0].conj().T/np.sqrt(2.)
        return kronall(L),-1.,True
    # A rank-two alternating tensor times the qubit spins on all active sites.
    k=j-1
    H=kronall([frame(3) for _ in range(k)])
    p,r=frame(2**k).T
    J=kronall([np.array([[0.,1.],[-1.,0.]])]*k)
    C=H@(np.outer(p,r)-np.outer(r,p))@J.T@H.conj().T/np.sqrt(2.)
    if k<n:
        F=frame(3**(n-k))
        C=np.kron(C,np.outer(F[:,0],F[:,1].conj()))
    return C,0.,True

def test():
    assert __debug__
    err=0.
    counts=[0,0,0]
    def same(a,b):
        nonlocal err
        err=max(err,float(abs(a-b)))
    def ge(a,b):
        nonlocal err
        err=max(err,float(b-a))
    for n in (2,3,4):
        dims=(3,)*n
        m=3**(n-1)
        for rep in range(8):
            for j in range(n+2):
                A,h,stat=example(n,j)
                if stat:same(q(A,dims,.5)+h,0.)
                counts[min(2,j)]+=1
                for axis in range(n):
                    W=frame(3,3)
                    X=np.moveaxis(A.reshape(dims+dims),[axis,n+axis],[0,n]).reshape(3,m,3,m)
                    H=np.kron(W,np.eye(m))
                    C=H.conj().T@X.reshape(3*m,3*m)@H
                    X=C.reshape(3,m,3,m)
                    U,S,V=np.linalg.svd(C,full_matrices=False)
                    a,b=S[:2]
                    x=norm2(U[:m,:2])
                    y=norm2(V[:2,:m])
                    r=norm2(C[:m])
                    s=norm2(C[:,:m])
                    D=C[:m,:m]
                    d=norm2(D)
                    T=X.trace(axis1=0,axis2=2)
                    K=C[m:,m:]
                    L=q(K,(2,)+dims[1:],.5)+h*norm2(K)
                    F=lambda Y:q(Y,dims[1:],.5)+h*norm2(Y)
                    B=sum(F(X[0,:,l,:]) for l in (1,2))
                    Bp=sum(F(X[l,:,0,:]) for l in (1,2))
                    E=.5*q(D,dims[1:],.5)+h*d
                    c=cross(T-D,D,dims[1:])
                    same(norm2(K),1-r-s+d)
                    ge(r*s/b**2,d)
                    ge(a*a*x*y,d)
                    ge(a*a*(x+y),r+s)
                    ge(vals(K)[2],max(0.,a*np.sqrt(max(0.,1-x-y))-b)**2)
                    if n==4:
                        ge(L-h*norm2(K),vals(K)[2]/17)
                    Z,w=z(2)/1.4
                    Y=C.copy()
                    Y[:m]*=Z
                    Y[:,:m]*=w.conjugate()
                    cost=q(Y,dims,.5)+h*norm2(Y)
                    same(cost,L+B*abs(Z)**2+Bp*abs(w)**2+E*abs(Z*w)**2-(Z*w.conjugate()*c).real)
                    same(L-E,q(C,dims,.5)+h-(B+Bp+2*E-c.real))
                    if stat:
                        same(L,E)
                        same(B,Bp)
                        same(F(D)+B,.5*cross(T,D,dims[1:]))
                        same(cost,E*abs(1-Z*w.conjugate())**2+B*abs(Z-w)**2)
    print('complex controls, eigenmatrices, spin zeros',counts)
    print('worst identity or inequality error %.4g'%err)
    assert err<3e-12
if __name__=='__main__':test()
