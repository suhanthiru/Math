"""Check the rounded constants exactly and test the flattening identities.

The random complex tests are algebra regressions, not a substitute for
the rank argument or the three-copy premise.
"""
from fractions import Fraction as Q


def constants():
    r2=Q(14143,10000)
    r3=Q(17321,10000)
    r5=Q(22361,10000)
    assert r2**2>2 and r3**2>3 and r5**2>5
    e=Q(1,25000)
    assert 12*Q(1,10**10)<e**2
    assert Q(1,32)-2*e**2>Q(1,6)**2
    assert 1/(Q(1,6)-r2*e)<7
    assert 1+r3/2+r2<4 and 5*r2/4+r2*e<2
    def bound(x):
        return r5*x*(2+x)+(1+x)*(r2+x)
    assert bound(Q(7))<210 and Q(3,2)*210==315
    assert Q(8246,10000)**2<Q(17,25)
    assert (Q(8246,10000)-Q(2,5)*r2)/4>Q(64,1000)
    assert (4*315+2)*e<Q(51,1000)
    assert 1/(Q(4,5)-r2*e)<Q(13,10)
    assert bound(Q(13,10))<16 and Q(3,2)*16==24
    assert Q(1,8)>Q(1,9)
    assert 12*(4*24+2)**2<120000
    assert (Q(1,3)*(1-2*Q(499,1000)))**2/120000==Q(1,270000000000)
    print('Rational upper and lower bounds passed')


def matrix_tests():
    import numpy as np
    from numpy.linalg import norm,svd
    rng=np.random.default_rng(11143)
    def c(shape):
        return rng.normal(size=shape)+1j*rng.normal(size=shape)
    def frame():
        return np.linalg.qr(c((81,2)))[0].T.reshape(2,3,3,9)
    def flat(U):
        return U.transpose(0,2,3,1).reshape(2,27,3)
    def rest(u,v):
        return np.einsum('ajb,cjd->abcd',u,v.conj()).reshape(27,27)
    def err(x):
        assert x<1.e-9,x
    N=0
    for scale in (0.,.000001,.01,1.):
        for _ in range(15):
            W=np.linalg.qr(c((3,3)))[0][:,:2].T
            def vec():
                x=c((3,9))
                return x/norm(x)
            p0=vec()
            q0=vec()
            U,V=frame(),frame()
            if scale<1:
                for a,Z in [(p0,U),(q0,V)]:
                    raw=W[:,:,None,None]*a+scale*Z
                    Z[:]=np.linalg.qr(raw.reshape(2,-1).T)[0].T.reshape(Z.shape)
                    for i in range(2):
                        z=np.vdot(Z[i],raw[i])
                        Z[i]*=z/abs(z)
            X,Y=flat(U),flat(V)
            F=X[0]@Y[0].conj().T
            P,s,Qh=svd(F,full_matrices=False)
            p=P[:,0]
            q=Qh[0].conj()
            L=np.column_stack([x.conj().T@p for x in X])
            B=np.column_stack([y.conj().T@q for y in Y])
            G=L.conj().T@B
            E=B@np.linalg.inv(G)@L.conj().T
            J=np.eye(3)-E
            K=np.kron(J.T,np.eye(9))
            T=rest(U[0],V[0])
            err(norm(J@J-J))
            err(norm(p.conj()@X[0]@J))
            err(norm(K@T@K-rest(np.einsum('ab,bcd->acd',J.T,U[0]),
                                np.einsum('ab,bcd->acd',J.conj(),V[0]))))
            assert norm(K@T@K)<=norm(J,2)*norm(X[0]@J@Y[0].conj().T)+1.e-9
            e=max(norm(F-X[1]@Y[1].conj().T),norm(T-rest(U[1],V[1])),
                  np.hypot(norm(X[0]@Y[1].conj().T),norm(X[1]@Y[0].conj().T)))
            assert norm(np.kron(B.T,np.eye(9))@T)<=np.sqrt(5)*e+1.e-9
            assert norm(T@np.kron(L.conj(),np.eye(9)))<=np.sqrt(5)*e+1.e-9
            assert norm(s[1:])<=np.sqrt(2)*e+1.e-9
            N+=1
    print('Complex algebra regression cases passed',N)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use assertions')
    constants()
    matrix_tests()
