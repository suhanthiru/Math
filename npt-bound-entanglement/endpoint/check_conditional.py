"""Regression checks of the all-copy plane criterion. NumPy only."""
from itertools import permutations
from math import factorial,prod
import numpy as np

rng=np.random.default_rng(191907)
def frame(n,r=2):
    return np.linalg.qr(rng.normal(size=(n,r))+1j*rng.normal(size=(n,r)))[0]

def norm2(x):return np.vdot(x,x).real

def project(x,k,s,anti=False):
    y=np.zeros_like(x)
    for p in permutations(range(3)):
        o=list(range(3*k))
        for h,t in enumerate(p):o[s+h*k]=s+t*k
        sign=(-1)**sum(p[r]>p[q] for r in range(3) for q in range(r+1,3)) if anti else 1
        y+=sign*x.transpose(o)
    return y/6

def tests(A,n):
    assert A.shape==(3**n,2)
    assert norm2(A.conj().T@A-np.eye(2))<1.e-18
    a=(A/np.sqrt(2)).reshape((3,)*n+(2,))
    out=np.zeros((n,n))
    old=np.zeros(n)
    tail=[]
    for i in range(n):
        X=np.moveaxis(a,i,0).reshape(3,-1)
        s=np.linalg.svd(X,compute_uv=False)
        tail.append(s[-1]**2)
        if s[-1]<1.e-12:continue
        # Contract the alternating line at i, normalized.
        w=np.einsum('i,j,k->ijk',*X)
        omega=project(w,1,0,True)*np.sqrt(6)
        assert abs(norm2(omega)-prod(s)**2)<1.e-12
        omega=omega.reshape(((3,)*(n-1)+(2,))*3)
        oldterm=omega
        for j in range(n-1):oldterm=oldterm-project(oldterm,n,j,True)
        old[i]=norm2(oldterm)
        for j in range(n):
            if i==j:continue
            y=omega
            for h in range(n):
                if h==i:continue
                t=h-int(i<h)
                y=y-project(y,n,t,True) if j==h else project(y,n,t)
            out[i,j]=norm2(y)
    return min(tail),out.sum(),old.sum()

def case(A,n,label,zero):
    t,R,d=tests(A,n)
    assert (R<1.e-18)==zero
    m=n-1
    B=prod(factorial(i) for i in range(1,n+1))**2
    L=prod(factorial(2*i)*factorial(2*i+1) for i in range(1,m+1))
    assert R+1.e-14>=2*t/(64*m*6**m*n**3*B**2*L)
    print('n',n,label,'nu %.8g R %.8g old %.8g'%(2*t,R,d),flush=True)
    return R,d

if __name__=='__main__':
    for n in (2,3,4):
        P=frame(3**n)
        R,_=case(P,n,'random',False)
        if n==4:
            R1,_=case(P@frame(2),n,'frame-change',False)
            assert abs(R1-R)<1.e-12
        for m in range(1,n+1):
            W=np.ones((1,1))
            for i in range(m):W=np.kron(W,frame(3))
            X=np.kron(W@frame(2**m),frame(3**(n-m),1))
            _,old=case(X,n,'active-%d'%m,True)
            if n==4 and m==1:assert old>1.e-6
            case(np.linalg.qr(X+.001*P)[0],n,'perturbed-%d'%m,False)
    print('passed')
