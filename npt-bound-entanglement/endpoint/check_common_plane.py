"""Small direct tests of the complex symmetric Pauli remainder proof.
Numerical regression, not the proof. Run with NumPy and check_adaptive.py.
"""
from itertools import product
import numpy as np
from check_adaptive import norm2,q
P=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
circle=np.array([[1,1j,0],[1,-1j,0]])/np.sqrt(2.)
rng=np.random.default_rng(193110)

def pauli(x,n):
    X=x.reshape((3,)*n)
    for _ in range(n):X=np.tensordot(X,P,axes=(0,0))
    return X.transpose(tuple(range(0,2*n,2))+tuple(range(1,2*n,2))).reshape(2**n,2**n)
def t(x,y,n):
    return norm2(pauli(x,n)@pauli(y,n).conj().T)/(2**n)
def sym(x,y):
    return .5*(np.outer(x,y)+np.outer(y,x))
def value(x,y,n):
    return q(sym(x,y),(3,)*n,.5)
def z(n):
    x=rng.normal(size=n)+1j*rng.normal(size=n);return x/np.linalg.norm(x)
def check():
    assert __debug__
    err=0.;cases=0
    def eq(a,b):
        nonlocal err
        e=abs(a-b)/(1+abs(a)+abs(b))
        assert e<1.e-11
        err=max(float(e),err)
    for n in range(1,5):
        for _ in range(10):
            u=z(3**n);w=z(3**n)
            if n==1:eq(value(u,w,n),t(u,w,n)/2)
            a=u.reshape(3,-1);b=w.reshape(3,-1)
            a[2]=b[2]=0
            v=value(u,w,n)
            r=t(u,w,n)
            f=circle.conj()@a
            g=circle.conj()@b
            T=2*sum(t(x,y,n-1) for x,y in zip(f,g))
            eq(T,r)
            # Three Pauli bases of the physical plane, off-diagonal slices.
            bases=(np.eye(2),np.array([[1,1],[1,-1]])/np.sqrt(2.),circle[:,:2])
            total=0.;reference=0.
            for B in bases:
                for i in (0,1):
                    x=B[i].conj()@a[:2];y=B[i].conj()@b[:2]
                    p=B[1-i]@a[:2];r1=B[1-i]@b[:2]
                    sl=.5*(np.outer(x,r1)+np.outer(y,p))
                    total+=q(sl,(3,)*(n-1),.5)/2
            for x,y in zip(f,g):reference+=value(x,y,n-1)/2
            eq(v,total)
            assert total>=reference-1.e-11
            O=np.linalg.qr(rng.normal(size=(3,3)))[0]
            eq(r,t((O@a).ravel(),(O@b).ravel(),n))
            eq(v,value((O@a).ravel(),(O@b).ravel(),n))
            cases+=1
    print('complex symmetric plane tests',cases,'largest scaled error',err)
    print('passed')
if __name__=='__main__':check()
