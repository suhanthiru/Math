import numpy as np
from itertools import permutations
rng=np.random.default_rng(9823)
F=np.eye(9).reshape(3,3,3,3).transpose(1,0,2,3).reshape(9,9)
for _ in range(40):
 V=np.linalg.qr(rng.normal(size=(9,2))+1j*rng.normal(size=(9,2)))[0]
 x=V.reshape(3,3,2)/np.sqrt(2)
 def project(W):
    H=np.kron(W,W).reshape([3]*8).transpose(0,2,1,3,4,6,5,7).reshape(81,81)
    A=np.kron(V,np.eye(9))
    return A.conj().T@H@A
 C=project(np.eye(9)-F/2)
 H=np.einsum('ijr,klp,iakb,jcld->racpbd',x.conj(),x,(2*np.eye(9)-F).reshape([3]*4),(2*np.eye(9)-F).reshape([3]*4)).reshape(18,18)
 # Apply Psi on both physical factors of the normalized projector.
 w=x.conj().reshape(-1)
 omega=np.outer(w,w.conj()).reshape(3,3,2,3,3,2)
 for site in [0,1]:
    a=omega.swapaxes(0,site).swapaxes(3,3+site)
    traced=np.trace(a,axis1=0,axis2=3)
    a=np.einsum('ij,arbp->iarjbp',np.eye(3),traced)-a/2
    omega=a.swapaxes(0,site).swapaxes(3,3+site)
 pt=omega.transpose(2,3,4,5,0,1).reshape(18,18)
 assert np.allclose(C,2*pt,atol=1e-13,rtol=0)
 assert np.allclose(H,2*C,atol=1e-13,rtol=0)
 alt=det=0
 for a in [x,x.swapaxes(0,1)]:
    b=a.reshape(3,6);rho=b@b.conj().T
    det+=np.linalg.det(rho)
    alt+=(1-3*np.trace(rho@rho)+2*np.trace(rho@rho@rho))/2
 assert np.allclose(alt,3*det)
 assert np.allclose((33*H-8*alt*np.eye(18))/66,C-4/11*det*np.eye(18))
print('40 direct normalization comparisons passed')
