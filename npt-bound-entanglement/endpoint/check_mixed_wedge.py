"""Physical checks for mixed-wedge.md. Uses plain array contractions."""
from itertools import product
from math import prod,sqrt
from fractions import Fraction
import numpy as np
from check_adaptive import z,frame,q,norm2

def unit(X):return X/np.linalg.norm(X)
def pd(X,Y,dims):
    return float(q(X@Y.conj().T,dims,.5))
def hmat(A,dims,j):
    # Exterior basis 12,20,01 represented by dual coordinates.
    n=len(dims);rem=dims[:j]+dims[j+1:]
    U=np.moveaxis(A.reshape(dims+(2,)),j,0).reshape(3,-1,2)
    H=np.cross(U.T[0,:,None,:],U.T[1,None,:,:],axis=-1).reshape(rem+rem+(3,))
    for i in range(n-1):H=(H+H.swapaxes(i,n-1+i))/2
    return H.reshape(-1,3)
def mix(A,B,dims,j):
    H=hmat(A,dims,j)
    V=np.moveaxis(B.reshape(dims+(2,)),j,0).reshape(3,-1)
    g=norm2(H@V)
    e=np.linalg.eigvalsh(V@V.conj().T)[0]
    return g,norm2(H),e
def direct_aaab(A,B,dims,j):
    # The unused third a factor contributes its full squared norm.
    other=dims[:j]+dims[j+1:]+(2,)
    def mov(Z):
        return np.moveaxis(Z.reshape(dims+(2,)),j,0).reshape(3,-1)
    U,V=mov(A),mov(B)
    N=len(other)
    x=sum(np.einsum('i,j,k->ijk',U[a],U[(a+1)%3],V[(a+2)%3])
         -np.einsum('i,j,k->ijk',U[a],U[(a+2)%3],V[(a+1)%3])
          for a in range(3))/np.sqrt(6.)
    T=x.reshape(other*3)
    for i in range(N-1):T=(T+T.swapaxes(i,N+i))/2
    return norm2(T)*norm2(A)

def haar():
    # Tensor-product quadrature on (|z0|^2,relative phase).
    xx,ww=np.polynomial.legendre.leggauss(5)
    for x,w in zip((xx+1)/2,ww/2):
        for h in range(9):
            z1=np.array([sqrt(x),np.exp(2j*np.pi*h/9)*sqrt(1-x)])
            yield w/9,z1,np.array([-z1[1].conjugate(),z1[0].conjugate()])

def test():
    assert __debug__
    assert 882*3*2==5292 and 5292*4==21168 and Fraction(21168,8)==2646
    G=0.;err=0.;ncase=0;worst=np.inf
    def eq(x,y):
        nonlocal err
        err=max(err,float(np.max(abs(x-y))))
    def ge(a,b):
        nonlocal err
        err=max(err,float(b-a))
    for w,x,y in haar():
        v=np.kron([x[0]**2,sqrt(2)*x[0]*x[1],x[1]**2],y)
        G=G+w*np.outer(v,v.conj())
    eq(np.linalg.eigvalsh(G),np.array([1/12]*4+[1/3]*2))
    for n in range(1,6):
        dims=(3,)*n;N=3**n
        for h in range(7):
            A=unit(z(N,2))
            if h==0:A=frame(N)/sqrt(2)
            if h==1:A=unit(A@np.diag([1.,0.]))
            if h==2:A=unit(A@np.diag([1.,.001]))
            if n>3:
                t=A.reshape(dims+(2,))
                for k in range(n-3):
                    T=np.moveaxis(t,k,0);T[2]=0
                A=unit(t.reshape(N,2))
            B=unit(z(N,2))
            e=pd(A,B,dims);total=0.
            for j in range(max(0,n-3),n):
                g,r,u=mix(A,B,dims,j)
                ge(g,r*u)
                total+=g
                if n<=3:
                    eq(3*direct_aaab(A,B,dims,j),g)
                    M=z(2,2);Q=np.linalg.inv(M.conj().T)
                    s=1/np.linalg.norm(M,2)**2
                    ge(mix(A@M,B@Q,dims,j)[0],s*abs(np.linalg.det(M))**2*g)
            rate=5292*4**max(0,n-3)/2**max(0,3-n)
            ge(e*rate,total)
            if total>1.e-12:worst=min(worst,e*rate/total)
            if n==4:
                a=A.reshape(3,-1,2);b=B.reshape(3,-1,2)
                B0=b.copy();B0[2]=0;B0=B0.reshape(N,2)
                E=0.;values=np.zeros(3)
                for w,x,y in haar():
                    X=np.tensordot(x,a[:2],1)
                    Y=np.tensordot(y,b[:2],1)
                    E+=3*w*pd(X,Y,(3,)*3)
                    values+=w*np.array([mix(X,Y,(3,)*3,i)[0] for i in range(3)])
                eq(E,pd(A,B0,dims))
                for j in range(3):ge(12*values[j],mix(A,B0,dims,j+1)[0])
                eq(e,E+sum(pd(r,b[2],(3,)*3) for r in a))
            ncase+=1
        print('sites',n,'cases',ncase,'error',err,flush=True)
    print('total',ncase,'min measured ratio to bound',worst,'largest discrepancy',err)
    assert err<1.e-11
if __name__=='__main__':test()
