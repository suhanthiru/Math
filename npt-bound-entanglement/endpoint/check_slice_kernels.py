"""Exact small Gaussian-integer tests of slice-kernels.md. Requires NumPy."""
import numpy as np
from itertools import product
from math import prod

def gram(C,k):
    # Columns of the list are indexed by the first axis.
    m=len(C)
    Q=np.zeros((m,m),complex)
    for mask in range(1<<k):
        T=C.reshape((m,)+(3,)*(2*k))
        n=k
        for j in reversed(range(k)):
            if mask>>j&1:
                T=T.trace(axis1=1+j,axis2=1+n+j)
                n-=1
        X=T.reshape(m,-1)
        Q+=(-1)**(k-n)*2**n*(X.conj()@X.T)
    return Q

def integer(z):
    assert z.imag==0 and z.real==int(z.real) and abs(z)<2**53
    return int(z.real)

def norm2(z):return integer(z.real)**2+integer(z.imag)**2
def fro2(M):return sum(norm2(z) for z in M.flat)
def triple(a,b,c):
    x,y=integer(a.real),integer(a.imag)
    u,v=integer(b.real),integer(b.imag)
    return (x*u-y*v)*integer(c.real)-(x*v+y*u)*integer(c.imag)

def minors(K):
    assert np.array_equal(K,K.conj().T)
    a,b,c=map(integer,K.diagonal())
    d,e,f=K[0,1],K[1,2],K[2,0]
    p,q,r=a*b-norm2(d),b*c-norm2(e),c*a-norm2(f)
    det=a*b*c-a*norm2(e)-b*norm2(f)-c*norm2(d)+2*triple(d,e,f)
    assert min(a,b,c,p,q,r,det)>=0
    return p+q+r,det

def trial(A,B,site):
    C=A@B.conj().T
    assert max(abs(C.real).flat)<=4 and max(abs(C.imag).flat)<=4
    D=np.moveaxis(C.reshape((3,)*8),(site,site+4),(0,1)).reshape(9,27,27)
    Q=gram(D,3)
    t=integer(np.trace(Q))
    value=2*t-integer(Q[::4,::4].sum())
    assert value==integer(gram(C[None],4)[0,0])>=0
    R=Q.reshape((3,)*4)
    d=t*t+fro2(R.trace(axis1=1,axis2=3))-fro2(R.trace(axis1=0,axis2=2))-fro2(Q)
    def K(x):return np.einsum('i,ijkl,k->lj',np.conj(x),R,x)
    moment=0
    for x in product((0,1+1j,-1+1j,1-1j,-1-1j),repeat=3):
        moment+=4**x.count(0)*2*minors(K(x))[0]
    assert moment==512*d
    grid=[minors(K([1,a+b*1j,c+e*1j]))[1] for a,b,c,e in product(range(7),repeat=4) if a+b+c+e<=6]
    assert len(grid)==210
    return value,grid.count(0),d,integer(Q[0,0])

if __name__=='__main__':
    rng=np.random.default_rng(314159)
    def r(n):return rng.integers(-1,2,(n,2))+1j*rng.integers(-1,2,(n,2))
    u=np.eye(3,dtype=complex)[:,:2]
    a,b=r(81),r(81)
    s,t=r(27)[:,0:1],r(27)[:,1:2]
    ghz=np.eye(81,dtype=complex)[:,[0,40]]
    p,q=a.copy(),b.copy()
    p[:27]=q[:27]=np.kron(u,np.eye(9)[:,0:1])
    v=b.copy()
    v[54:]=0
    cases=[('random',a,b),('GHZ',ghz,ghz*[1,-1]),('spectators',np.kron(u,s),np.kron(u,t)),
           ('aligned',p,q),('thin',a,v)]
    for name,A,B in cases:
        for site in range(4):
            for side,(X,Y) in enumerate([(A,B),(B,A)]):
                z,g,d,h=trial(X,Y,site)
                if name in ('GHZ','spectators'):assert z==d==0 and g==210
                else:assert z>0
                if name=='aligned' and site==0:assert h==0 and 0<g<210 and d>0
                if name=='thin' and site==0 and side==0:assert g==210 and d>0
                if name=='random':assert g==0 and d>0
                print(name,site,side,'16q',z,'singular',g,'64D',d,'8h00',h)
    print('40 trials passed')
