"""Stress the rank reduction, plane attachment and exchange arguments."""
import numpy as np
from scipy.linalg import expm
from cqc import (X,Z,I2,proj,unit,ket,random_vec,gram,fourier,basis,info,
                 reduce,tables,bloch)
from search import likelihood
from reflections import T,S,losses

def log_support(A):
    l,U = np.linalg.eigh(A)
    m=l>1.e-11
    return (U[:,m]*np.log(l[m]))@U[:,m].conj().T

def station(M):
    a,b=reduce(M)
    L=np.kron(log_support(a),np.eye(3))+np.kron(I2,log_support(b))
    for V,p in zip([np.eye(6),basis(2,3)],tables(M)):
        h=likelihood(p)[0].reshape(-1)
        # At zeros the stationarity formula allows any finite number.
        h[p.ravel()<1.e-13]=7.
        L+=(V*h)@V.conj().T
    return log_support(M)-L

def test_stationarity_on_range_and_rotations():
    rng=np.random.default_rng(91919)
    for N in (np.eye(6),np.kron(I2,np.column_stack([ket(3),unit([0.,1.,1.])]))):
        for U in (N,N[:,1:]):
            rho=U@gram(random_vec(rng,(U.shape[1],7)))@U.conj().T
            g=station(rho)
            assert abs(np.trace(rho@g)-info(rho)['gap'])<3.e-13
            # The range rotations include directions that open absent cells.
            for A in (np.eye(6),U@U.conj().T):
                X0=random_vec(rng,(6,6))
                d=A@X0@A
                d=d/np.linalg.norm(d)
                def pert(t):
                    V=expm(t*d)
                    a=V@rho@V.conj().T
                    return info(a/a.trace())['gap']
                h=3.e-6
                dr=d@rho+rho@d.conj().T
                dr-=rho*np.trace(dr)
                assert abs(np.trace(dr@g)-(pert(h)-pert(-h))/(2*h))<2.e-8

def test_missing_cell_versus_kernel():
    # A single zero cell in each basis, with nonorthogonal normals.
    # There must be a supported perturbation with negative t log(1/t) term.
    e,f=ket(6),basis(2,3)[:,0]
    U=np.linalg.qr(np.array([e,f]).T)[0]
    K=U@U.conj().T
    rho=(np.eye(6)-K)/4
    a,b=reduce(rho)
    assert min(np.linalg.eigvalsh(a)[0],np.linalg.eigvalsh(b)[0])>.1
    p,q=tables(rho)
    assert (p<1.e-14).sum()==(q<1.e-14).sum()==1
    for sign in [-1,1]:
        tau=proj(unit(e+sign*f))
        k=np.trace(tau@(proj(e)+proj(f)-K)).real
        assert abs(k-sign/np.sqrt(6))<1.e-13
        def slope(t):
            return (info((1-t)*rho+t*tau)['gap']-info(rho)['gap'])/t
        h=2.e-5
        assert abs((slope(h/4)-slope(h))/np.log(4)-k)<4.e-5

def test_invariance_and_attachment():
    rng=np.random.default_rng(5)
    V=basis(2,3)
    P=(np.eye(6)+T[0])/2
    for i in range(60):
        r=gram(random_vec(rng,(6,i%6+1)))
        m=sum(np.linalg.matrix_power(V,j)@r@np.linalg.matrix_power(V,j).conj().T
              for j in range(4))/4
        assert info(m)['gap']>=-1.e-13
        y=P@m@P
        y/=np.trace(y)
        p,q=tables(y)
        assert np.max(abs(p-q))<1.e-13
        u=gram(random_vec(rng,(2,1+i%2)))
        t=rng.uniform()
        a=t*y+(1-t)*np.kron(u,(np.eye(3)-S[0])/2)
        assert info(a)['gap']>=t*info(y)['gap']-3.e-13
        if i<9:
            for j in range(9):
                W=np.kron(I2,np.linalg.matrix_power(np.roll(np.eye(3),1,axis=0),j//3)
                          @np.diag((fourier(3)[:,1]*np.sqrt(3))**(j%3)))
                assert np.linalg.norm(W@P@W.conj().T-(np.eye(6)+T[j])/2)<1.e-13
                assert abs(info(W@a@W.conj().T)['gap']-info(a)['gap'])<1.e-12

def test_pinching_increases_gap_for_all_planes():
    u=np.array([10,0,-3,0,-9j,1+3j])
    r=(np.eye(6)+9*proj(u))/1806
    f,g=losses(r)
    assert np.max(f)<-.0083 and .1754<info(r)['gap']<.1755
    for d,J in zip(f,T):
        assert abs(info((r+J@r@J)/2)['gap']+d-info(r)['gap'])<2.e-13
    v=np.kron(bloch(.1,0.,.3),np.eye(3)/3)-r
    h=1.e-7
    assert max(abs((losses(r+h*v)[0]-losses(r-h*v)[0])/(2*h)
                   -np.einsum('ijk,kj->i',g,v).real))<1.e-7
