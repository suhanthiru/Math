"""Optional, independent numerical checks of the defect identities."""
import itertools as it
import numpy as np
from math import comb

rng=np.random.default_rng(234691)
def random(shape):
    return rng.normal(size=shape)+1j*rng.normal(size=shape)


def marginal(a,n,L):
    S=tuple(L)+tuple(i for i in range(n+1) if i not in L)
    d=np.prod([3 if i<n else 2 for i in L],dtype=int)
    U=a.reshape((3,)*n+(2,)).transpose(S).reshape(d,-1)
    return U@U.conj().T


def terms(a,b,n):
    p=2*np.linalg.norm(marginal(b,n,[n])-.5*np.eye(2))**2
    h=0.
    for i in range(n):
        x=marginal(a,n,[n,i])-marginal(b,n,[n,i])
        x-=np.kron(.5*np.eye(2),x[:3,:3]+x[3:,3:])
        h+=2*np.linalg.norm(x)**2
    ab=np.outer(a,b).reshape(((3,)*n+(2,))*2)
    y=ab.copy()
    for j in range(n+1):
        y+=(-1 if j<n else 1)*y.swapaxes(j,j+n+1)
    w=np.vdot(ab,y).real
    return np.array([p,h,w])


def direct(a,b,n):
    v=np.zeros((3,n+1))
    P,U,V=v
    for j in range(n+1):
        for L in it.combinations(range(n),j):
            x,y=[marginal(t,n,L) for t in (a,b)]
            r,s=[marginal(t,n,L+(n,)) for t in (a,b)]
            P[j]+=(np.linalg.norm(x)**2+np.linalg.norm(y)**2)/(2*comb(n,j))
            U[j]+=np.vdot(x,y).real/comb(n,j)
            V[j]+=np.vdot(r,s).real/comb(n,j)
    w=sum((-1)**j*comb(n,j)*(U[j]+V[j]) for j in range(n+1))
    h=2*n*(2*(P[n-1]-V[1])-P[1]+U[1])
    q=sum((-.5)**j*comb(n,j)*V[j] for j in range(n+1))
    return q,h,w,2*P[n]-1


def qtrace(C,n):
    ans=0.
    for k in range(n+1):
        for L in it.combinations(range(n),k):
            Y=C.reshape((3,)*(2*n))
            for j,i in enumerate(reversed(L)):
                Y=np.trace(Y,axis1=i,axis2=i+n-j)
            ans+=(-.5)**k*np.linalg.norm(Y)**2
    return ans


def normalize(X):return X/np.linalg.norm(X)
def frame(n):return np.linalg.qr(random((n,2)))[0]


def tests():
    err=[]
    for n in (3,4):
        D=3**n
        for j in range(48):
            if n==3:
                a=frame(D)/np.sqrt(2)
                b=normalize(random((D,2))) if j else np.column_stack([normalize(random(D)),np.zeros(D)])
            else:
                s=np.sqrt(rng.dirichlet([1.,1.]))
                a,b=frame(D)*s,frame(D)*s
            C=a@b.conj().T
            p,h,w=terms(a,b,n)
            q,H,W,P=direct(a,b,n)
            err.extend([abs(q-qtrace(C,n)),abs(h-H),abs(w-W)])
            if n==3:
                z=np.linalg.svd(C,compute_uv=False)[:2]**2
                err.append(abs(p-((z[0]-z[1])/sum(z))**2))
                assert q+1.e-12>=p/26000+h/17000+w/5000
            else:err.append(abs(P-p))
    for n in (3,4):
        for m in range(1,n+1):
            V=np.array([[0,1],[-1,0]])
            U=np.array([[1.]])
            for i in range(m):U=np.kron(U,V)
            for j in range(5):
                X=frame(2**m)
                Y=U@X.conj()@V
                J=np.array([[1.]])
                for i in range(m):J=np.kron(J,frame(3))
                a=normalize(np.kron(J@X,random((3**(n-m),1))))
                b=normalize(np.kron(J@Y,random((3**(n-m),1))))
                err.extend(abs(terms(a,b,n)))
                err.append(abs(qtrace(a@b.conj().T,n)))
    print('96 random pairs, 35 spin pairs, maximum residual',max(err))
    assert max(err)<1.e-10


if __name__=='__main__':tests()
