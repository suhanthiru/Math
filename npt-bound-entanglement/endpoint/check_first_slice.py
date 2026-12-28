"""Small integer contraction checks for (2) and (3), separate from the L3 proof."""
import numpy as np
from itertools import product,combinations
def norm2(A):
    v=np.vdot(A,A)
    assert v==int(v.real) and abs(v)<2**48
    return int(v.real)
def marg(C,n,S):
    A=C.reshape((3,)*(2*n))
    m=n
    for i in sorted(S,reverse=True):
        A=np.trace(A,axis1=i,axis2=i+m)
        m-=1
    return A
def sl(A,B):
    C=A@B.conj().T
    return 4*norm2(C)+norm2(A)*norm2(B)+norm2(np.trace(C))-2*sum(norm2(marg(C,3,[j])) for j in range(3))
def direct(A,B):
    # A and B can be unbalanced. Use N'=tr(A*A) tr(B*B).
    C=A@B.conj().T
    R=0
    for i in range(4):
        a=np.moveaxis(A.reshape(3,3,3,3,2),i,0).reshape(3,-1)
        b=np.moveaxis(B.reshape(3,3,3,3,2),i,0).reshape(3,-1)
        R+=norm2(a.conj().T@b)
    S=[sum(norm2(marg(C,4,J)) for J in combinations(range(4),j)) for j in range(5)]
    p,u,v,w,H=S
    return 16*p+4*norm2(A)*norm2(B)+w-6*u,4*u+R+4*H-4*v
def audit(A,B):
    d,f=direct(A,B)
    total=diag=0
    for i in range(4):
        a=np.moveaxis(A.reshape(3,3,3,3,2),i,0).reshape(3,27,2)
        b=np.moveaxis(B.reshape(3,3,3,3,2),i,0).reshape(3,27,2)
        for j,k in product(range(3),repeat=2):
            z=sl(a[j],b[k])
            assert z>=0
            total+=z
            if j==k:diag+=z
        # For each j<k, sum over four phases cancels every
        # term except matched phase degrees, recovering both cross terms.
        for j,k in combinations(range(3),2):
            m=sum(sl(a[j]+h*a[k],b[j]+h*b[k]) for h in (1,-1,1j,-1j))
            assert m%4==0
            diag+=m//4-sum(sl(a[r],b[t]) for r,t in product([j,k],repeat=2))
    # diag originally contains only the common diagonal. The full swap
    # inserts its off-diagonal terms with the same coefficient.
    assert total==d and diag==f and d+f>=0 and 3*d-f>=0
    print('constant',d,'swap',f,'unscaled end tests',d+f,3*d-f)
if __name__=='__main__':
    assert __debug__
    rng=np.random.default_rng(1704)
    for _ in range(4):
        audit(*(rng.integers(-1,2,(81,2))+1j*rng.integers(-1,2,(81,2)) for i in range(2)))
    x=np.zeros((27,2),complex);x[0,0]=x[9,1]=1
    a=(x.reshape(3,3,3,2)[:,0,0,:])
    u=np.diag([1,1,0]).reshape(9)
    v=np.diag([1,-1,0]).reshape(9)
    X=np.kron(a,u[:,None]);Y=np.kron(a,v[:,None])
    assert sl(X,Y)==0
    print('nonnormal equality passed')
