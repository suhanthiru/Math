"""Regression for the symmetric range reduction, independent of the SDP."""
from fractions import Fraction as F
from math import factorial, comb
from itertools import product
import numpy as np

def spectrum(m,k,r):
    h=m+k+2-r
    return sum(F((-1)**j*comb(r,j)*comb(h,j),2**j*comb(m,j)) for j in range(r+1))
def beta(m,k,r):
    def B(a,b):return F(factorial(a)*factorial(b),factorial(a+b+1))
    return sum(F(comb(r,j)*(-1)**j,2**j)*B(m-j,k+1-r) for j in range(r+1))/B(m,k+1-r)
def exact():
    count=0
    for m in range(22):
        for k in range(m+1):
            for r in range(k+1):
                x=spectrum(m,k,r)
                assert x==beta(m,k,r)
                if r%2:assert (x>0)-(x<0)==(m-k>1)-(m==k)
                else:assert x>0
                count+=1
    print('checked rational eigenvalues',count)

def S(n):
    tags=[tuple(x.count(j) for j in range(3)) for x in product(range(3),repeat=n)]
    names=sorted(set(tags))
    Q=np.eye(len(names))[[names.index(t) for t in tags]]
    return Q/np.sqrt(Q.sum(0))
def compressed(m,k):
    H=S(m)
    Ui=np.kron(H,np.eye(3**k))
    T=Ui.reshape([3]*(m+k)+[-1])
    for i in range(k):
        Y=np.moveaxis(T,(i,m+i),(0,1))
        Z=Y-.5*np.eye(3).reshape([3,3]+[1]*(m+k-1))*Y.trace(axis1=0,axis2=1)
        T=np.moveaxis(Z,(0,1),(i,m+i))
    return Ui.T@T.reshape(Ui.shape)
def check(m,k):
    A=compressed(m,k)
    P=np.kron(np.eye(comb(m+2,2)),S(k))
    C=P.T@A@P
    B=A-(A@P)@P.T
    e=np.linalg.eigvalsh(B)
    assert e[0]>-1.e-11 and np.linalg.norm(B@P)<1.e-11
    def dim(m,k):
        return comb(m+2,2)*comb(k+2,2)-comb(m+1,2)*comb(k+1,2)
    t=np.array(sorted(a for r in range(k+1)
                      for a in [float(spectrum(m,k,r))]*dim(m-r,k-r)))
    assert np.max(abs(np.linalg.eigvalsh(C)-t))<1.e-11
    if m>k:assert np.linalg.eigvalsh(A)[0]>-1.e-11
    print(m,k,'dim',len(A),'symmetric minimum',round(t[0],8),
          'nonsymmetric negative count',sum(e < -1.e-11),'nullity',sum(abs(e)<1.e-11)-len(C))
def wedge():
    rng=np.random.default_rng(784111)
    def vec():return rng.normal(size=3)+1j*rng.normal(size=3)
    W=np.zeros((9,3))
    for i in range(3):
        j=(i+1)%3;l=(i+2)%3
        W[3*j+l,i]=1/np.sqrt(2);W[3*l+j,i]=-1/np.sqrt(2)
    for _ in range(200):
        u=vec();v=vec();s=np.vdot(u,v)
        L=s*np.eye(3)-.5*np.outer(u.conj(),v)
        Z=.5*s*(s*np.eye(3)+np.outer(v,u.conj()))
        assert np.linalg.norm(W.T@np.kron(L,L)@W-Z)<1.e-12
    print('checked 200 complex skew-pair factorizations')
if __name__=='__main__':
    exact();wedge()
    for m in range(1,5):
        for k in range(1,m+1):check(m,k)
