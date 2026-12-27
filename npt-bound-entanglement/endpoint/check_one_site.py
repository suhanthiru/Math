"""Numerical regression for the analytic identities in one-site.md.
No search/solver modules are imported. Uses NumPy only.
"""
from check_bell import op,rand,adj,rng,nform,J,eps,basis
import numpy as np

Q=basis[:,[2,0,3,1]]
tol=1.e-7


def q(X,m):
    return np.vdot(X,op(X,m)).real


def b(X,Y,m):
    return np.vdot(X,op(Y,m))


def mixing(Y,Z,k):
    n=3**k
    U,Ky=np.linalg.qr(Y)
    V,Kz=np.linalg.qr(Z)
    W=np.kron(U,V)
    N0=adj(W)@op(W.reshape(n,n,4),k,True).reshape(n*n,4)
    A,B,N=nform(N0)
    T=adj(Q)@N@Q
    assert np.linalg.norm(T.imag)<tol
    p,H=np.linalg.eigh(T.real)
    L=np.linalg.solve(A,Ky)
    R=np.linalg.solve(B,Kz)
    t=np.linalg.det(L)*np.linalg.det(R)
    O=H.T@adj(Q)@np.kron(L,R)@Q/np.sqrt(t)
    p=p*abs(t)
    D=np.diag(p)
    N=adj(O)@D@O
    T=np.kron(Y,Z)@Q
    assert np.linalg.norm(N-adj(T)@op(T.reshape(n,n,4),k,True).reshape(n*n,4))<tol
    assert np.linalg.norm(O.T@O-np.eye(4))<tol
    assert p[1]<3*p[0]
    w=O[:,0]
    x=np.r_[-w[1].real,w[0].real,0.,0.]
    x=x/np.linalg.norm(x) if np.linalg.norm(x)>1.e-10 else np.eye(4)[0]
    r=w.imag@x
    z=O.T@(x-1j*r*w)/np.sqrt(1+r*r)
    s=N[0,0].real
    assert abs(z[0])<tol and abs(z@z-1)<tol
    a=z[1:].real/np.linalg.norm(z[1:].real)
    c=z[1:].imag
    h=c/np.linalg.norm(c) if np.linalg.norm(c)>1.e-9 else np.linalg.svd(a[None,:])[2][-1]
    M=np.column_stack([a,h,np.cross(a,h)])
    K=M.T@N[1:,1:]@M
    d=K.diagonal().real
    def f(i,j):
        return np.sqrt(max(0.,(d[i]+d[j])**2-4*K[i,j].imag**2))
    score=np.array([f(0,1)-d[2],f(0,2)-d[1]])
    gamma=.5*(f(0,1)+d[0]-d[1])
    assert score.mean()<=gamma+tol and gamma<=np.vdot(z,N@z).real+tol and max(0,gamma)<3*s+tol
    i=score.argmin()
    cols=[]
    for sg in [1.,-1.]:
        v=Q[:,1:]@(M[:,0]+1j*sg*M[:,i+1])/np.sqrt(2)
        R=v.reshape(2,2)
        assert np.linalg.norm(R-R.T)<tol and abs(np.linalg.det(R))<tol
        cols.append(np.linalg.svd(R)[0][:,0])
    G=np.column_stack(cols)
    assert np.linalg.norm(adj(G)@G-np.eye(2))<tol
    return G,3*s-score[i]


def test(k,product=True):
    n=3**k
    Y,Z=rand(n,3),rand(n,3)
    v=rand(n,3)
    u=rand(n,3)
    if product:
        u[:,1:]=0
        G,slack=mixing(Y[:,1:],Z[:,1:],k)
        for t in (Y,Z,u,v):
            t[:,1:]=t[:,1:]@G
    M=(np.outer(u.T.ravel(),v.T.ravel().conj())+
       np.outer(Y.T.ravel(),Z.T.ravel().conj()))
    T=M.reshape(3,n,3,n).transpose(0,2,1,3)
    X=T[0,0]
    R=T[1,1]+T[2,2]
    A=sum(q(T[i,j],k) for i in (1,2) for j in (1,2))
    B=sum(q(T[0,i],k)+q(T[i,0],k) for i in (1,2))
    e=np.sqrt([q(T[i,i],k) for i in (1,2)])
    w=e/sum(e)
    avg=0
    for i in (1,2):
        for phase in (1,1j,-1,-1j):
            a=phase/np.sqrt(w[i-1])
            H=X+a*T[i,0]-a.conjugate()*T[0,i]-abs(a)**2*T[i,i]
            avg+=w[i-1]*q(H,k)/4
    pred=q(X,k)+B+sum(e)**2-2*b(X,R,k).real
    assert abs(pred-avg)<tol
    gap=2*A-q(R,k)-sum(e)**2
    assert abs(2*q(M,k+1)-avg-B-gap)<tol
    K=T[1:,1:].transpose(0,2,1,3).reshape(2*n,2*n)
    a0,b0=np.linalg.svd(K,compute_uv=False)[:2]
    assert 2*q(M,k+1)>=B-b0*(2*a0+np.sqrt(4*a0*a0+b0*b0))-tol
    if product:
        assert abs(gap-slack)<tol and gap>0
        assert 2*q(M,k+1)>=B
    return avg,gap


if __name__=='__main__':
    for k in (1,2,3):
        V=np.array([test(k) for _ in range(60)])
        W=np.array([test(k,False) for _ in range(20)])
        print('active sites',k,'factored controls',len(V),'minima',V.min(axis=0),
              'unrestricted slice identities',len(W))
