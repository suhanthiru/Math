"""Rational constants and physical controls for local-margin.md."""
import numpy as np
from fractions import Fraction as F
from check_adaptive import z,frame,norm2,q
from check_mixed_wedge import hmat,mix,unit
from check_alignment import operators

def exp(n):return F(1,10**n)
def arithmetic():
    assert 2*exp(190)<exp(94)**2
    assert F(1,54000)-2*exp(94)>F(1,55000)
    assert 3*5292*4//2+850000000<10**9
    items=((2,F(1,55000),2*exp(19),1901*exp(13)),
           (3,exp(19),exp(35),1400*exp(13)),
           (4,exp(35),F(0),5734*exp(14)))
    for k,g,w,upper in items:
        c=F(k+1,2)*F(5,12)**(k-1)
        h=k*6**k/c
        L=10**9*exp(94)/g
        assert L<=exp(50)
        Q=2*L
        assert 2*exp(94)+L<=Q
        eta=h/g*(Q if k==4 else 5**k*(2**(5-k)*Q+6*w))
        print('k',k,'coefficient',h,'eta upper',eta,'decimal',float(eta))
        assert eta<upper<2*exp(10)
    e=2*exp(10)
    assert 4*e<F(1,2)
    assert 4*e<(3*exp(5)-exp(47))**2
    assert 2*e<(21*exp(6)-exp(25))**2
    assert 8*(51*exp(6))**2<F(1,6000)**2
    print('rational constants passed')
def drop(A,i,v):
    D=(3,)*4+(2,)
    M=np.moveaxis(A.reshape(D),i,0).reshape(3,-1)
    return np.moveaxis((M-np.outer(v,v.conj()@M)).reshape(D),0,i).reshape(81,2)
def weak(A,i):
    M=np.moveaxis(A.reshape((3,)*4+(2,)),i,0).reshape(3,-1)
    return np.linalg.eigh(M@M.conj().T)[1][:,0]
def controls():
    assert __debug__
    dims=(3,)*4
    worst=0.
    def ge(x,y):
        nonlocal worst
        worst=max(worst,float(y-x))
    def eq(x,y):
        ge(x,y);ge(y,x)
    def weights(A):return np.array([norm2(hmat(A,dims,i)) for i in range(4)])
    for m in range(32):
        A=frame(81)/np.sqrt(2);B=unit(z(81,2))
        if m>=8:
            k=2+(m//4)%3
            e,U,W,T=operators(k)
            f=np.linalg.qr(T@z(3**k,2))[0]/np.sqrt(2)
            s=unit(z(3**(4-k),1));v=unit(z(3**(4-k),1))
            X=np.kron(f,s);Y=np.kron(U@f.conj()@e.T,v)
            d=[.1,.001,1.e-7,0.][m%4]
            A=np.linalg.qr(X+d*A)[0]/np.sqrt(2);B=unit(Y+d*B)
        i=(m//2)%4
        u=weak(A,i)
        A0=drop(A,i,u)
        t=norm2(A-A0);C=A@B.conj().T;C0=A0@B.conj().T
        eps=q(C0,dims,.5)
        ge(q(C,dims,.5)+np.sqrt(2*t),eps)
        ge(eps,0.)
        w=weights(A0)
        ge(2*t,np.max(weights(A)-w))
        ge(10584*eps,sum(mix(A0,B,dims,j)[0] for j in range(4) if j!=i))
        ge(850000000*max(0.,eps),w[i]*norm2(B-drop(B,i,u)))
        k=2+m%3
        J=np.argsort(-w)[:k]
        Z=B.copy()
        total=0.
        for j in J:
            v=u if j==i else weak(B,j)
            total+=norm2(B-drop(B,j,v))
            Z=drop(Z,j,v)
        l=norm2(B-Z)
        ge(total,l)
        eq(norm2(Z)+l,1.)
        ge(10**9*max(eps,0.),min(w[J])*l)
        ge(2*eps+l,q(A0@Z.conj().T,dims,.5))
    print('projection and seminorm controls',m+1,'maximum error',worst)
    assert worst<1.e-10
if __name__=='__main__':arithmetic();controls()
