"""Independent Gaussian-integer replay of the rank-two phase inequality."""
import numpy as np
from math import prod

rng=np.random.default_rng(835021)
def draw(m,n):
    return rng.integers(-1,2,(m,n))+1j*rng.integers(-1,2,(m,n))
def pair(z):
    assert z.real==int(z.real) and z.imag==int(z.imag) and abs(z)<2**53
    return int(z.real),int(z.imag)
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def mul(x,y):return x[0]*y[0]-x[1]*y[1],x[1]*y[0]+x[0]*y[1]
def scale(a,x):return a*x[0],a*x[1]
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def norm2(x):return dot(x,x)

def contract(C,dims,mode):
    # tr[(Tr_J C)^2] or squared Frobenius norm. Inputs are Gaussian integers.
    k=len(dims)
    v=0j
    for mask in range(1<<k):
        H=C.reshape(tuple(dims)*2)
        n=k;d=len(C)
        for j in reversed(range(k)):
            if mask>>j&1:
                H=H.trace(axis1=j,axis2=n+j)
                n-=1;d//=dims[j]
        H=H.reshape(d,d)
        if mode=='r':
            v+=(-1)**(k-n)*2**n*np.sum(H*H.T)
        else:
            v+=(-1)**(k-n)*np.vdot(H,H)
    return pair(v)

def check(A,B,dims,m=0):
    C=A@B.conj().T
    T=B.conj().T@A
    assert pair(np.trace(T))==pair(np.trace(C))
    # Tr^2, twice the trace of the squared traceless part, 2^n r
    u=mul(pair(np.trace(T)),pair(np.trace(T)))
    D=2*T-np.trace(T)*np.eye(2)
    v=plus(scale(2,pair(np.sum(C*C.T))),scale(-1,u))
    assert scale(2,v)==pair(np.sum(D*D.T))
    r=contract(C,dims,'r')
    L=norm2(pair(np.trace(T)))
    M4=pair(np.vdot(D,D))[0]
    f,g,R,k=dot(r,u),dot(r,v),norm2(r),dot(u,v)
    assert norm2(u)==L*L and 4*norm2(v)<=M4*M4
    # 2 times the left hand side handles the scale of v and M4
    assert 2*abs(2*f*g-R*k)<=R*L*M4
    assert norm2(mul(mul((r[0],-r[1]),(r[0],-r[1])),mul(u,v)))==R*R*L*L*norm2(v)
    assert mul(mul((r[0],-r[1]),(r[0],-r[1])),mul(u,v))[0]==2*f*g-R*k
    if m:
        assert R==0 and L*M4==0 and k==0
        if m%2:
            assert M4==0 and v==(0,0)
            if len(dims)%2==0:
                for X in [A,B]:
                    assert contract(X@X.conj().T,dims,'e')==(0,0)
        else:assert L==0
    return R*L*M4>0 and 2*abs(2*f*g-R*k)==R*L*M4

def spin(n,m):
    # An arbitrary basis of the active plane need not be an isometry.
    J=np.array([[0,1],[-1,0]])
    U=draw(2**m,2)
    W=1; L=1
    for _ in range(m):
        W=np.kron(W,J)
        L=np.kron(L,np.eye(3)[:,:2])
    return (np.kron(L@U,draw(3**(n-m),1)),np.kron(L@W@U.conj()@J.T,draw(3**(n-m),1)))

if __name__=='__main__':
    n0=n1=n2=0
    for n in range(1,6):
        dims=(3,)*n
        for _ in range(35):
            A,B=draw(3**n,2),draw(3**n,2)
            check(A,B,dims)
            n0+=1
            n2+=check(A.real,B.real,dims)
            n0+=1
        for m in range(1,n+1):
            for _ in range(7):
                check(*spin(n,m),dims,m)
                n1+=1
        print('qutrit count',n,'running phase tests',n0,'spin tests',n1)
    assert n2>0
    print('nonzero saturated real controls',n2)
    print('passed')
