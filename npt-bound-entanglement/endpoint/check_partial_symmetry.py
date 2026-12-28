"""Integer tests of all local identities in partial-symmetry.md.
No SDP or sampled vectors. Requires Python 3 and NumPy. 
"""
import numpy as np
from itertools import permutations

def swap(n,i,j):
    v=np.arange(3**n).reshape([3]*n).swapaxes(i,j).ravel()
    return np.eye(3**n,dtype=np.int64)[v]

def sym(m):
    x=np.arange(3**m).reshape([3]*m)
    return sum(np.eye(3**m,dtype=np.int64)[x.transpose(p).ravel()] for p in permutations(range(m)))

def I(n):
    return np.eye(3**n,dtype=np.int64)

def pt(A,m,k):
    return A.reshape(3**m,3**k,3**m,3**k).transpose(0,3,2,1).reshape(A.shape)

def B(m,k):
    X=I(m+k).reshape([3]*(m+k)+[-1])
    for i in range(k):
        U=np.moveaxis(X,(i,m+i),(0,1))
        Y=2*U-np.eye(3,dtype=np.int64).reshape([3,3]+[1]*(m+k-1))*U.trace(axis1=0,axis2=1)
        X=np.moveaxis(Y,(0,1),(i,m+i))
    return X.reshape(3**(m+k),-1)

def averaged_entry(m,k):
    # (m!)^2 2^k times R_{m,k}, extended by zero off the symmetric input
    n=3**(m+k)
    X=B(m,k).reshape([3]*m+[-1])
    avg=sum(X.transpose(p+(m,)) for p in permutations(range(m)))
    Z=avg.reshape(n,n).T.reshape([3]*m+[-1])
    avg=sum(Z.transpose(p+(m,)) for p in permutations(range(m)))
    return avg.reshape(n,n)

def main():
    J=np.zeros((9,3),dtype=np.int64)     # sqrt(2) times the exterior isometry
    for i in range(3):
        a,b=(i+1)%3,(i+2)%3
        J[3*a+b,i]=1
        J[3*b+a,i]=-1
    assert np.array_equal(J.T@J,2*I(1))
    R=averaged_entry(2,2)
    V=np.kron(I(2),J)
    # V^T R V = 32*(I/4 + 3 Pi_3/4) on S_2 tensor H
    assert np.array_equal(V.T@R@V,4*np.kron(sym(2),I(1))+4*sym(3))
    A=np.kron(J,J)
    assert np.array_equal(A.T@B(2,2)@A,12*I(2))
    assert not np.any(A.T@B(2,2)@V@np.kron(sym(2),I(1)))
    print("two sites. checked AA, SA and AA-to-SA")
    R=averaged_entry(2,1) # 8R21
    # 4R21=30*(Pi2/6 tensor I - Pi3^Gamma/10)
    assert np.array_equal(R,5*np.kron(sym(2),I(1))-pt(sym(3),2,1))
    print("rectangular Haar integral checked in all 27 by 27 entries")
    R3=averaged_entry(3,3) # 288 R33
    d=3**6
    for i,j in ((0,1),(1,2),(0,2)):
        s=np.arange(d).reshape([3]*6).swapaxes(i+3,j+3).ravel()
        assert np.array_equal(R3[s],R3[:,s])
    W=sum(I(3)-swap(3,i,j) for i,j in ((0,1),(1,2),(2,0)))
    assert np.array_equal(W@(9*I(3)-W),3*(6*I(3)-sym(3)))
    # compress to alternating first pair on the right
    V=np.kron(I(3),np.kron(J,I(1)))
    C=V.T@R3@V                 # 576 times the compressed operator
    # factors on (0,3) and (1,2,4) followed by the two symmetric projections
    P=np.kron(sym(3),I(2))
    F=np.kron(sym(2),R).reshape([3]*10)
    order=(0,2,3,1,4)
    D=F.transpose(order+tuple(5+i for i in order)).reshape(P.shape)
    # P=6Pi, F=16*(P+ tensor R21)
    assert np.array_equal(C,P@D@P)
    print("three sites. verified commutation, complement cover and alternating compression")
if __name__=='__main__':
    main()
