"""Numerical consistency controls for the projection geometry. No optimizer."""
from projection_floor import floors
import numpy as np
rng=np.random.default_rng(1329)
def z(*shape):return rng.normal(size=shape)+1j*rng.normal(size=shape)
def unit(v):return v/np.linalg.norm(v)
def span(n):return np.linalg.qr(z(n,2))[0]
def test():
    assert __debug__
    err=0.
    for n in [2,3,4]:
        d=3**n
        for j in range(32):
            U,V=span(d),span(d)
            s=unit(np.array([1.,rng.uniform(.547,1.)]))
            c=unit(z(2))
            w=V@(c/s)
            C=(U*s)@V.conj().T
            i=j%n
            v=unit(z(3))
            P=np.kron(np.eye(3**i),np.kron(np.outer(v,v.conj()),np.eye(3**(n-i-1))))
            X=(np.eye(d)-P)@C
            g=(np.eye(d)-P)@(U@c)
            Y=C-np.outer(g,w.conj())/(w.conj()@w)
            t=np.linalg.norm(g)**2/np.linalg.norm(c/s)**2
            for Z in [X,Y]:
                err=max(err,abs(np.vdot(Z,C)-np.vdot(Z,Z)),np.linalg.norm(Z-Z@V@V.conj().T))
            err=max(err,abs(np.linalg.norm(C-Y)**2-t),np.linalg.norm(Y@w-P@(U@c)))
            # Tightness of the real two-dimensional overlap bound when q(Y)=0.
            # Use the model I-(1+h)|C><C| on the tangent subspace containing C.
            h=t/(1-t)
            err=max(err,abs(np.vdot(Y,Y)-(1+h)*abs(np.vdot(Y,C))**2))
    print('96 complex tests, worst projection error',err,flush=True)
    assert err<1.e-12
    th,a,b,s,d,e=map(float,floors())
    # Probe both branches, including the extreme small-eigenvalue corner.
    y=np.linspace(b,.5,4097)
    f=(1-y)*(y-a)
    L=(.5-a)*y+(.5-y)*(b-2*a)
    assert np.min(f-L)>-1.e-15
    m=0
    for _ in range(2000):
        x=rng.dirichlet([.3,.3,.3],4)
        x=np.sort(a+(1-3*a)*x)[:,::-1]
        t=1-x[:,0]
        if min(t)<b or sum(t)<s:continue
        assert np.sum(x.prod(1))>=(e if max(t)>.5 else d)-1.e-15
        m+=1
    print('tested',m,'admissible marginal profiles and 4097 chord points')
if __name__=='__main__':test()
