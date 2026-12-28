"""Direct compression, normalization and pair-removal controls.
Complex floating point. These checks are separate from the proof.
"""
from itertools import product
import numpy as np
from numpy.linalg import norm,eigvalsh,qr,det
from pathlib import Path
rng=np.random.default_rng(39006412)
def random(m,n):
    return rng.standard_normal((m,n))+1j*rng.standard_normal((m,n))
def sites(A,i,n,f):
    # first n factors are qutrits, trailing factor is the environment
    d=[3]*n+[len(A)//3**n]
    X=np.moveaxis(A.reshape(2*d),(i,n+1+i),(-2,-1))
    if f=='trace':X=X.trace(axis1=-2,axis2=-1)[...,None,None]*np.eye(3)
    else:X=X.trace(axis1=-2,axis2=-1)[...,None,None]*np.eye(3)-.5*X
    return np.moveaxis(X,(-2,-1),(i,n+1+i)).reshape(A.shape)
def q(A,n):
    Y=A
    for j in range(n):Y=Y-.5*sites(Y,j,n,'trace')
    return np.vdot(A,Y).real
def operator():
    R=np.eye(9)-.5*np.eye(9).reshape(3,3,3,3).swapaxes(0,1).reshape(9,9)
    return np.kron(R,R).reshape([3]*8).transpose(0,2,1,3,4,6,5,7).reshape(81,81)
def omega(U):
    a=U.conj().reshape(-1)/np.sqrt(2)
    P=np.outer(a,a.conj())
    return sites(sites(P,0,2,'psi'),1,2,'psi')
def Delta(U):
    R=(U@U.conj().T/2).reshape(3,3,3,3)
    return sum(det(R.trace(axis1=i,axis2=i+2)).real for i in range(2))
def main():
    R=operator()
    errors=[];gaps=[];controls=[]
    for k in range(64):
        U=qr(random(9,2),mode='reduced')[0]
        if k==0:U=np.eye(9)[:,[0,3]]
        if k==1:U=np.eye(9)[:,[0,4]]
        if k==2:U=np.column_stack([np.eye(3).ravel(),np.roll(np.eye(3),1,axis=1).ravel()])/np.sqrt(3)
        A=np.kron(U,np.eye(9))
        S=A.conj().T@R@A
        T=omega(U).reshape(9,2,9,2).transpose(1,2,3,0).reshape(18,18)
        errors.append(norm(S-2*T))
        d=4*Delta(U)/11
        gaps.extend([min(eigvalsh(S))-d,2*min(eigvalsh(omega(U)))-d])
        L=random(18,2);Z=random(81,2)
        if k==3:
            L=np.kron(np.array([[1.],[0.]]),np.eye(9)[:,[0,3]])
            Z=np.kron(np.eye(9)[:,[1]],np.eye(9)[:,[0,3]])
        X=L@Z.conj().T
        C=np.kron(U,np.eye(9))@X
        slice_sum=sum(q(X[i:i+9,j:j+9],2) for i in range(0,18,9) for j in range(0,81,9))
        controls.append((q(C,4)-d*slice_sum)/norm(C)**2)
        if k==3:assert abs(controls[-1])<1.e-12 and d>0
    print('normalized Choi identities',len(errors),'max error',max(errors))
    print('identity-subtracted spectra',len(gaps),'least',min(gaps))
    print('pair controls',len(controls),'least normalized slack',min(controls),'spectator slack',controls[3])
    assert max(errors)<1.e-11 and min(gaps)>-1.e-11 and min(controls)>-1.e-11
if __name__=='__main__':main()
