"""Numerical checks of the analytic stationary slice inequalities and exact scalar algebra."""
import numpy as np
from fractions import Fraction as F
from itertools import product
from check_slice_kernels import gram

rng=np.random.default_rng(612031)
def iso(m,d):
    return np.linalg.qr(rng.normal(size=(m,d))+1j*rng.normal(size=(m,d)))[0]

def spin(j):
    e=np.array([[0,1],[-1,0]])
    U=iso(2**j,2)
    J=1
    L=1
    for i in range(j):
        J=np.kron(J,e)
        L=np.kron(L,iso(3,2))
    A=np.kron(L@U,iso(3**(4-j),1))
    B=np.kron(L@J@U.conj()@e.T,iso(3**(4-j),1))
    return A@B.conj().T

def outer(u):return np.outer(u,u.conj())
def norm(X):return np.linalg.norm(X.ravel())
def scalar(u):return float(np.real(u))
def controls(Q,s):
    I=np.eye(3).ravel()
    R=Q.reshape((3,)*4)
    A=R.trace(axis1=1,axis2=3)
    B=R.trace(axis1=0,axis2=2).T
    err=max(norm(A-B),norm(Q@I-(2+s)*A.ravel()))
    assert err<2.e-8
    S=np.trace(Q).real
    if S<1.e-9:
        assert norm(Q)<1.e-8
        return err,0,0
    Q=Q/S
    p,U=np.linalg.eigh(A/S)
    p=p[::-1]
    P=1-2*p@p
    D=1-norm(Q)**2
    r=p[-1]
    assert r>=s/(1+2*s)-1.e-9 and p[0]<=(6+2*s)/(11+10*s+3*s*s)+1.e-9
    assert p[0]-p[1]<=2*r+1.e-9
    assert P>=48*r/55-1.e-9 and -1.e-9<=D<=2*P-3*s/11+1.e-9
    for i in range(5):
        V=iso(3,3) if i else U[:,::-1]
        K=np.kron(V,V.conj())
        H=K.conj().T@Q@K
        h=H.diagonal().real.reshape(3,3)
        G=H[::4,::4].real
        m=h.sum(axis=1)
        t=np.array([.5*(h[j,k]+h[k,j]) for j,k in [(1,2),(2,0),(0,1)]])
        d=h.diagonal()
        assert min(h.ravel())>-1.e-9
        for a,b,c in [(0,1,2),(1,2,0),(2,0,1)]:
            p0=d[c]-s*(1-2*m[c])
            assert abs(G[a,b]-(1+s)*(.5-m[c])-t[c])<1.e-9
            assert abs(p0-d[a]-d[b]-4*t[c]+2*G[a,b])<1.e-9
            assert p0>=2*t[c]-1.e-9
            assert (1+s)*m[c]<=np.sqrt(max(d[c],0))*(np.sqrt(max(0,d[a]))+np.sqrt(max(0,d[b])))+1.e-9
            total=0.
            for w in (1,-1,1j,-1j):
                y=(np.eye(3)[a]+w*np.eye(3)[b])/np.sqrt(2)
                z=(np.eye(3)[a]-w*np.eye(3)[b])/np.sqrt(2)
                g=np.kron(y,z.conj())
                total+=np.vdot(g,H@g).real
            assert abs(total-p0+2*t[c])<1.e-9
            assert abs(G[a,c]-G[b,c])<=np.sqrt(max(0,d[c]*(p0-2*t[c])))+sum(t)-t[c]+1.e-9
    return err,P,D

def verify():
    assert F(6,11)**2+(1-F(6,11)-F(1,8))**2+F(1,8)**2<F(7,16)
    for f,lo,hi in [(lambda r:2-7*r,0,F(1,11)),(lambda r:F(20,11)-4*r-1/(121*r),F(1,11),F(5,22)),
                    (lambda r:8-12*r-1/r,F(5,22),F(1,3))]:
        assert min(f(lo),f(hi))>=F(48,55)
    n=0
    for r,T,u,k in product((F(0),F(1,17),F(3,8),F(3,4)),repeat=4):
        delta=r+u-k
        p=[(1-r+delta)/2,(1-r-delta)/2,r]
        t=[(T-k+u)/2,(T-k-u)/2,k]
        d=[a-T+b for a,b in zip(p,t)]
        P=1-2*sum(y*y for y in p)
        D=1-sum(y*y+2*(F(1,2)-a+b)**2+2*b*b for a,b,y in zip(p,t,d))
        g=2*sum(a*b for a,b in zip(p,t))-T*T-5*sum(b*b for b in t)
        assert D==F(3,2)*P+g
        assert P/2-g==r-T+r*T+F(7,2)*T*T-3*r*r+(u-r)**2+k*(1-2*r-5*T+2*u)+7*k*k
        n+=1
    print('rational scalar identity checks',n)

if __name__=='__main__':
    verify()
    for j in [1,2,3,4]:
        data=[]
        for _ in range(8):
            C=spin(j)
            for i in range(4):
                X=np.moveaxis(C.reshape((3,)*8),(i,i+4),(0,1)).reshape(9,27,27)
                data.append(controls(gram(X,3)/8,0))
        print('active',j,'spin cases',len(data),'max error',np.max(np.abs(data)))
    # Synthetic block-positive Q with scalar marginals, for s>0.
    # These need not admit any physical realization.
    I=np.eye(3).ravel()
    for s in [0,.001,.01,.1,.25,.5,.9]:
        a=(1-s)/24
        b=(5+3*s)/24
        Q=a*np.eye(9)+b*outer(I)
        assert abs(np.trace(Q)-1)<1.e-10
        print('abstract s',s,'(err, P, D)',controls(Q,s))
    print('passed')
