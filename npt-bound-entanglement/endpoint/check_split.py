"""Independent random and rational controls of the stationary determinant identity."""
import numpy as np
from fractions import Fraction as F
from itertools import permutations
from check_slice_kernels import gram
from check_stationary_slices import spin
rng=np.random.default_rng(6255)
def conj(A):return A.conj().T
def norm2(A):return np.vdot(A,A).real
def herm(A):return (A+conj(A))/2
def arr(*shape):return rng.standard_normal(shape)+1j*rng.standard_normal(shape)
def partial(R):return R.reshape((3,)*4).trace(axis1=1,axis2=3)
def gamma(R):return R.reshape((3,)*4).transpose(0,3,2,1).reshape(9,9)
def kron(R):return np.kron(R,R).reshape((3,)*8).transpose(0,2,1,3,4,6,5,7)
F0=np.eye(9).reshape((3,)*4).transpose(1,0,2,3).reshape(9,9)
S0=.5*(np.eye(9)+F0)
W=np.zeros((9,3))
for i in range(3):
    j=(i+1)%3;k=(i+2)%3
    W[3*j+k,i]=1/np.sqrt(2)
    W[3*k+j,i]=-1/np.sqrt(2)
def synthetic(s,e=1.):
    U=S0@herm(arr(9,9))@S0
    U=e*(U-S0*np.trace(U)/6)+(3+s)/12*S0
    mu=2*partial(U)/(3+s)
    A=-(1+s)*W@(.5*np.eye(3)-mu.T)@conj(W)
    M=arr(3,3,3)
    N=sum(M.transpose(p) for p in permutations(range(3)))/6
    V=e*N.reshape(9,3)@conj(W)
    return U+A+V+conj(V)
def terms(R):
    Y=kron(R)
    def val(p):return Y.transpose(p+(4,5,6,7)).reshape(81,81).trace()
    D=L=0j
    for a,b,c in permutations(range(3)):
        v=val((a,b,c,3))-val((a,b,3,c))
        L+=v
        if c==2:D+=v
    return D.real,L.real
def test(R,s,positive=False):
    mu=partial(R)
    t=np.trace(mu).real
    h=norm2(mu)
    Q=gamma(R)
    w=np.eye(3).ravel()
    assert np.max(abs(Q@w-(2+s)*mu.ravel()))<2.e-10
    assert np.max(abs(partial(F0@R@F0)-mu))<2.e-10
    U=S0@R@S0
    V=S0@R@(np.eye(9)-S0)
    A=conj(W)@R@W
    assert np.max(abs(A+(1+s)*(.5*t*np.eye(3)-mu.T)))<2.e-10
    P=t*t-2*h
    D,L=terms(R)
    H=norm2(V)
    err=[D-(t*t-norm2(R)),L-((3+s)*(t*t-(1+s)*h)-2*norm2(U)-2*H),
         5*D-2*L-(D-(1-s*s)*P-4*H)]
    assert max(map(abs,err))<1.e-9
    if positive:
        assert 5*D-2*L>=-1.e-10
        assert D+2*H<=2*P-3*s*t*t/11+1.e-10
        assert H<=((1+s*s)*P-3*s*t*t/11)/6+1.e-10
    return np.max(abs(np.array(err)))
def exact():
    for a in range(9):
        for b in range(7):
            s=F(a,10);h=F(2+b,10)
            for u,v in [(F(1,6),F(2,7)),(F(2,3),F(1,10))]:
                D=1-u-(1+s)**2*(h-F(1,4))-2*v
                P=1-2*h
                L=(3+s)*(1-(1+s)*h)-2*u-2*v
                assert 5*D-2*L==D-(1-s*s)*P-4*v
    print('126 rational substitutions')
if __name__=='__main__':
    exact()
    err=[]
    for s in [0,.002,.01,.1,.5,.9]:
        for j in range(30):
            err.append(test(synthetic(s),s))
            R=synthetic(s,1.e-4)
            assert np.linalg.eigvalsh(gamma(R))[0]>0
            err.append(test(R,s,True))
    print('360 synthetic stationary checks, max error',max(err))
    err=[]
    for m in range(1,5):
        for j in range(8):
            C=spin(m)
            for i in range(4):
                X=np.moveaxis(C.reshape((3,)*8),(i,i+4),(0,1)).reshape(9,27,27)
                err.append(test(gamma(gram(X,3)/8),0,True))
    print('128 spin checks, max error',max(err))
