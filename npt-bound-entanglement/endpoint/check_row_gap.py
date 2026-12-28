"""Numerical cross-checks for row-gap.md using the physical matrices only."""
import numpy as np
from check_adaptive import rng,z,frame,norm2,q
from check_joint import kronall
from fractions import Fraction

E=np.array([[0.,1.],[-1.,0.]])
def mapply(X,dims):
    n=len(dims)
    F=X.reshape(dims+dims)
    for j,d in enumerate(dims):
        T=np.moveaxis(F,[j,n+j],[0,1])
        s=np.trace(T,axis1=0,axis2=1)
        T=T-.5*np.eye(d).reshape((d,d)+(1,)*(2*n-2))*s
        F=np.moveaxis(T,[0,1],[j,n+j])
    return F.reshape(X.shape)
def rows(X,n,i):
    return np.moveaxis(X.reshape((3,)*n+(2,)),i,0).reshape(3,-1,2)
def matrix(A,B,n):
    d=A.shape[1]
    dims=(3,)*(n-1)
    def part(V):
        # Columns of the map X -> sum M(X V_i^*) V_i
        R=np.zeros((2*d,2*d),complex)
        for j,W in enumerate(np.eye(2*d)):
            X=W.reshape(d,2)
            R[:,j]=sum(mapply(X@v.conj().T,dims)@v for v in V).ravel()
        return R
    U=part(B);V=part(A)
    T=mapply(sum(x@y.conj().T for x,y in zip(A,B)),dims)
    W=-.5*np.kron(T,np.eye(2))
    return np.block([[U,W],[W.conj().T,V]])
def area(F,k,i):
    L,R=np.moveaxis(F.reshape((2,)*(k+1)),i,0).reshape(2,-1,2)
    D=L@E@R.T
    X=D.reshape((2,)*(2*k-2))
    for j in range(k-1):X=(X+X.swapaxes(j,j+k-1))/2
    return norm2(X)
def spins(k,n):
    F=frame(2**k)/np.sqrt(2.)
    J=kronall([E]*k)
    U=kronall([frame(3) for _ in range(k)])
    A=U@F;B=U@J@F.conj()@E.T
    if k<n:
        s=z(3**(n-k),1);t=z(*s.shape)
        A=np.kron(A,s/np.linalg.norm(s))
        B=np.kron(B,t/np.linalg.norm(t))
    return A,B,F
def run():
    assert __debug__
    g=Fraction(1,32*30**3)
    assert g==Fraction(1,864000)
    eps=Fraction(1,12500000)
    assert 3*eps*Fraction(9,4)+(3*eps)**2/8<g/2
    assert 3*Fraction(1,6100000)*Fraction(9,4)+(3*Fraction(1,6100000))**2/8<g
    err=0.;counts=0
    def same(x,y):
        nonlocal err
        err=max(err,float(np.max(abs(x-y))))
    for n in range(1,5):
        for k in range(1,n+1):
            low=np.full(3,np.inf)
            for rep in range(6):
                A,B,F=spins(k,n)
                C=A@B.conj().T
                same(q(C,(3,)*n,.5),0.)
                w=np.array([area(F,k,i) for i in range(k)])
                assert w.sum()>=[0,.25,.25,.1875,.125][k]-1.e-12
                i=w.argmax()
                L=rows(A,n,i);R=rows(B,n,i)
                H=matrix(L,R,n)
                same(H,H.conj().T)
                ls=np.linalg.eigvalsh(H)
                same(ls[:2],0.)
                M=np.array([np.r_[x.ravel(),y.ravel()] for x,y in zip(L,R)]).T
                same(H@M,0.)
                same(np.linalg.eigvalsh(M.conj().T@M),np.array([0.,1.,1.]))
                bound=w[i]/(30**(k-1)*2**(n-k))
                assert ls[2]+1.e-12>=bound
                # Nonstationary perturbation, no assumptions about spectators.
                U=frame(3**n);V=frame(3**n)
                rho=10**(-1-rep)
                Ap=(A+rho*U);Ap/=np.linalg.norm(Ap)
                Bp=(B+rho*V);Bp/=np.linalg.norm(Bp)
                v=np.sqrt(norm2(Ap-A)+norm2(Bp-B))
                Lp=rows(Ap,n,i);Rp=rows(Bp,n,i)
                Mp=np.array([np.r_[x.ravel(),y.ravel()] for x,y in zip(Lp,Rp)]).T
                _,_,T=np.linalg.svd(M.conj().T@Mp)
                O=T.conj()
                Lp=(O@Lp.reshape(3,-1)).reshape(Lp.shape)
                Rp=(O@Rp.reshape(3,-1)).reshape(Rp.shape)
                X=Lp[-1];Y=Rp[-1]
                Z=np.r_[X.ravel(),Y.ravel()]
                same(M.conj().T@Z,0.)
                assert norm2(Z)<=v*v+1.e-14
                D=X@Y.conj().T
                K=Lp[:2].reshape(-1,2)@Rp[:2].reshape(-1,2).conj().T
                Q=q(Ap@Bp.conj().T,(3,)*n,.5)
                G=matrix(Lp,Rp,n)
                same(Q,q(K,(2,)+(3,)*(n-1),.5)+np.vdot(Z,G@Z)-.5*q(D,(3,)*(n-1),.5))
                g1=np.linalg.norm(G-H,ord=2)
                assert g1<=2.25*v+1.e-12
                assert Q+1.e-12>=(bound-2.25*v-.125*v*v)*norm2(Z)
                low=np.minimum(low,[w.sum(),ls[2],ls[2]/bound])
                counts+=1
            print('n',n,'k',k,'minima sum of areas, third eigenvalue and gap ratio',low,flush=True)
    print('tests',counts,'max absolute identity error',err)
    assert err<1.e-11
if __name__=='__main__':run()
