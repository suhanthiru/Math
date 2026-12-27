"""Independent controls for bell-projection.md, including an integer grid.
Use one BLAS thread, Python 3 and NumPy. No generated files.
"""
import numpy as np
from itertools import product
from fractions import Fraction as F


eps=np.array([[0.,1.],[-1.,0.]])
J=np.kron(eps,eps)
basis=np.column_stack([M.ravel() for M in
    [np.eye(2),1j*np.array([[0,1],[1,0]]),eps,1j*np.diag([1,-1])]])/np.sqrt(2)
rng=np.random.default_rng(148751)
tol=3.e-8


def bounds():
    assert max(F(6,7-v)+F(8,1+v) for v in [2,3])==F(58,15)<4
    assert F(3,2)+2<4
    # Re-express the weighted scalar bounds with exact integer tests.
    count=0
    for p in range(1,16):
        for q in range(p,3*p+1):
            for g in range(1,8*p+1):
                if g<q-p:
                    continue
                if g<=6*p:
                    assert 2*p+g<=8*p
                elif q<=2*p:
                    assert 2*p+g<=10*p and q-p<=2*(3*p-q)
                else:
                    assert 15*g*(p+q+g-q+p)<=58*(g-q+p)*(p+q)
                count+=1
    return count


def op(M,n,swap=False):
    # Work on raw physical tensor entries, never the invariant chart.
    A=M.reshape([3]*(2*n)+list(M.shape[2:]))
    for i in range(n):
        if swap:
            A=A-.5*A.swapaxes(i,n+i)
        else:
            T=np.moveaxis(A,(i,n+i),(-2,-1))
            T=T-.5*np.trace(T,axis1=-2,axis2=-1)[...,None,None]*np.eye(3)
            A=np.moveaxis(T,(-2,-1),(i,n+i))
    return A.reshape(M.shape)


def rand(*shape):
    return rng.standard_normal(shape)+1j*rng.standard_normal(shape)


def adj(x):
    return x.conj().T


def nform(N):
    # Alternating determinant-one whitening instead of optimizing trace.
    X=np.eye(2)
    Y=np.eye(2)
    for i in range(1000):
        Z=np.kron(X,Y)
        H=adj(Z)@N@Z
        R=H.reshape(2,2,2,2)
        A=R.trace(axis1=1,axis2=3)
        B=R.trace(axis1=0,axis2=2)
        if (np.linalg.norm(A-np.eye(2)*np.trace(H)/2)+np.linalg.norm(B-np.eye(2)*np.trace(H)/2))<1.e-12:
            return X,Y,H
        e,U=np.linalg.eigh(A if i%2==0 else B)
        S=(U*(np.prod(e)**.25/np.sqrt(e)))@adj(U)
        if i%2==0:
            X=X@S
        else:
            Y=Y@S
    raise AssertionError('whitening failed to converge')


def htest(p,z,w):
    B=np.diag(p)
    T=np.eye(4)*sum(p)*.5-B
    assert abs(z@z-1)<tol and abs(w@w-1)<tol
    a=z.real
    c=w.real
    f=w.imag
    g=p[-1]-p[0]
    u=np.vdot(w,B@w).real-p[0]
    x=a[3]**2/(a@a)
    assert np.sqrt(x)<(abs(c[3])+np.linalg.norm(f))/np.linalg.norm(c)+tol
    assert u+tol>=g*c[3]**2+2*p[0]*(f@f)
    assert u+tol>=(p[3]-p[1])*c[3]**2+(p[0]+p[1])*(f@f)
    Z=np.linalg.svd(a[None,:],full_matrices=True)[2][1:].T
    e,U=np.linalg.eigh(Z.T@B@Z)
    h=Z@U[:,-1]
    assert e[-1]>=max(p[2],p[3]-g*x)-tol
    assert h@T@h<=2*np.vdot(w,B@w).real+tol
    r=z.imag@h
    s1,s2=-r+np.sqrt(1+r*r),-r-np.sqrt(1+r*r)
    wt=np.array([-s2,s1])/(s1-s2)
    W=np.vstack([z+1j*s1*h,z+1j*s2*h])
    assert np.linalg.norm(wt@W-z)<tol and np.max(abs(np.diag(W@W.T)))<tol
    val=np.array([np.vdot(v,T@v).real for v in W])
    assert abs(wt@val-(np.vdot(z,T@z).real+h@T@h))<tol
    return W,wt


def sample(m):
    n=3**m
    U,V=(np.linalg.qr(rand(n,2))[0] for _ in range(2))
    Q=np.kron(U,V)
    N0=adj(Q)@op(Q.reshape(n,n,4),m,True).reshape(n*n,4)
    p0=np.sort(np.sqrt(np.linalg.eigvals(N0@J@N0.conj()@J)).real)
    X,Y,N=nform(N0)
    assert abs(np.linalg.det(X)-1)<tol and abs(np.linalg.det(Y)-1)<tol
    T=N.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
    D=np.kron(np.eye(2),eps)
    B=D@N@D.T
    assert np.linalg.norm(B+T-np.trace(N)*np.eye(4)/2)<tol
    C=adj(basis)@B@basis
    assert np.linalg.norm(C.imag)<tol
    p,O=np.linalg.eigh(C.real)
    assert np.max(abs(p-p0))<tol
    assert p[0]>=2.**-m-tol and p[-1]-p[0]<=1+tol
    if p[1]>3*p[0]+1.e-11:
        return 0
    O=basis@O
    K,L=rand(2,2),rand(2,2)
    Z=K@adj(L)
    W=K@eps@L.T@eps.T
    d=2*abs(np.linalg.det(Z))
    v=Z/np.sqrt(2*np.linalg.det(Z))
    w=v@(abs(np.linalg.det(L))*np.linalg.inv(L@adj(L)))
    assert abs(np.linalg.det(w)-.5)<tol
    assert np.linalg.norm(np.outer(w,w.conj())-np.outer(W,W.conj())/d)<tol
    zc,wc=adj(O)@v.ravel(),adj(O)@w.ravel()
    U=U@X;V=V@Y
    F,wt=htest(p,zc,wc)
    D0=np.outer(rand(n),rand(n).conj())
    y,z=U@K,V@L
    a=sum(np.vdot(R,op(R,m)).real for R in
          [np.outer(y[:,i],z[:,j].conj()) for i,j in product(range(2),repeat=2)])
    M=y@adj(z)
    q0=np.vdot(D0,op(D0,m)).real
    q=np.vdot(M,op(M,m)).real
    assert abs(np.vdot(D0,op(M,m)))**2<=q0*(2*a-q)+tol
    assert abs(a-q-d*np.vdot(wc,p*wc))<tol
    for v1 in F:
        A=(O@v1).reshape(2,2)
        assert abs(np.linalg.det(A))<tol
        dy=U@A@adj(V)
        assert abs(np.vdot(D0,op(dy,m)))**2<=q0*np.vdot(dy,op(dy,m)).real+tol
    return 1


def abstract():
    # Stress the estimate near the boundaries in Section 3.
    count=0
    for p in ([1,3,5,9],[1,3,3,3],[1,1,7,9],[1,2,6,9],[1,2,5,7],[1,1,1,1]):
        for _ in range(250):
            H=rand(2,2)
            V=np.linalg.qr(H)[0]
            r=rng.uniform(0,2.2)
            S=(V*np.exp([r,-r]))@adj(V)
            R=rand(2,2)
            R/=np.sqrt(2*np.linalg.det(R))
            Y=R@S
            O=basis@np.linalg.qr(rng.standard_normal((4,4)))[0]
            htest(np.array(p),adj(O)@Y.ravel(),adj(O)@R.ravel())
            count+=1
    return count


if __name__=='__main__':
    print('integer scalar tests',bounds())
    print('abstract frame tests',abstract())
    for m in (1,2,3):
        cnt=sum(sample(m) for _ in range(80))
        print('active sites',m,'tested',cnt,'of 80')
        assert cnt>60
