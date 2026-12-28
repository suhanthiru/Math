"""Regression tests for sharp-npt-window.md, with assertions enabled and NumPy."""
from functools import reduce
from itertools import product
from fractions import Fraction as F
import numpy as np
import check_sharp_margin as m
from check_sharp_margin import normsq, iso, z, partial, eq, ge
t0=1/3
b=2/3
eye=np.eye(3)
def outer(x):
    v=x.ravel()
    return np.outer(v,v.conj())
def kron(xs):
    return reduce(np.kron,xs)
def check_plane():
    e,f,g=eye
    P=outer(eye)/3
    S=outer(outer(e)-eye/3)/b
    D=np.diag([0,1,1,1,0,0,1,0,0])
    W=eye-outer(e)
    Q2=np.kron(W,W)-outer(W)/2
    eq(np.eye(9)-P-S,D+Q2)
    A=np.zeros((9,9),complex)
    for v in [f,g]+[(f+c*g)/np.sqrt(2.) for c in (1,-1,1j,-1j)]:
        for c in (1,-1,1j,-1j):
            u=c*v
            x=np.outer(e+u,e-u.conj())/2
            eq(np.trace(x),0)
            eq(normsq(x),1.)
            A+=outer(x)/24
    eq(np.eye(9)-P+S,16/3*A+D/3+7/9*Q2)
def blocks(C,n,i):
    return np.moveaxis(C.reshape((3,)*(2*n)),(i,n+i),(0,1)).reshape(3,3,-1)
def trial(C,n,G):
    U=[]
    vals=[]
    for i in range(n):
        X=blocks(C,n,i)
        T=np.einsum('iiu->u',X)
        d=T/np.linalg.norm(T) if T.any() else np.eye(1,len(T))[0]
        V=X@d.conj()
        v,u=np.linalg.eigh((V+V.conj().T)/2)
        v=np.maximum(v[::-1],0)
        u=u[:,::-1]
        if v[0]==0:v[0]=1
        v=v/np.linalg.norm(v)
        U.append(u)
        vals.append(v)
        ge(20*b**(-n)*G,normsq(X)-normsq(np.einsum('ij,ijk->k',((u*v)@u.conj().T).conj(),X)))
        L=sum(np.linalg.norm(X[j,j]) for j in range(3))**2-normsq(T)
        ge(4*b**(-n)*G,L)
    h=np.argmax([v[1]/v[0] for v in vals])
    T=kron(U)
    C=T.conj().T@C@T
    yc=np.diag(kron(vals))
    coef=np.vdot(yc,C)
    C=C*(coef.conj()/abs(coef) if coef!=0 else 1.)
    a=abs(coef)*np.prod([v[0] for j,v in enumerate(vals) if j!=h])*vals[h]
    a[2]=0
    ix=np.indices((3,)*n).reshape(n,-1)
    J=np.count_nonzero(np.delete(ix,h,axis=0),axis=0)
    r=a[ix[h]]
    Y=np.diag((J==0)*r)
    E=C-Y
    ge(80*n*b**(-n)*G,normsq(E))
    return C,Y,E,J,r,a.sum()
def modes(E,n):
    A=np.transpose(E.reshape((3,)*(2*n)),[k for j in range(n) for k in (j,n+j)]).reshape((9,)*n)
    P=outer(eye)/3
    out={():A}
    for j in range(n):
        now={}
        for key,X in out.items():
            Y=np.moveaxis(np.tensordot(P,X,axes=(1,j)),0,j)
            now[key+(1,)]=Y
            now[key+(0,)]=X-Y
        out=now
    return {k:normsq(X) for k,X in out.items()}
def example(n,k):
    N=3**n
    x,y=iso(N),iso(N)
    if k%4!=0:
        h=k%n
        x=kron([iso(3)[:,:2 if j==h else 1] for j in range(n)])
        if k%4==1:y=x
        if k%4==2:y=iso(N)
        if k%4==3:
            x=np.linalg.qr(x+1e-5*z(N,2))[0]
            y=np.linalg.qr(x+2e-5*z(N,2))[0]
    a=np.array([1.,[0.,.25,1.][k%3]])
    C=(x*a)@y.conj().T*np.exp(1j*.63)
    p,l=normsq(C),a.sum()**2
    dims=(3,)*n
    def q(X,t):
        return partial(X,dims,[t]*n)
    G=q(C,t0)-b**(n-1)*(p-t0*l)
    ge(G,0)
    C,Y,E,J,r,w=trial(C,n,G)
    V=modes(E,n)
    q0=q(E,t0)
    eq(V[(0,)*n],q0)
    eq(sum(V.values()),normsq(E))
    for key,val in V.items():
        if sum(key):
            ge(4*2**(-sum(key))*(q0+b**(n-1)*normsq(E)),val)
    for lam in (0,1/(1200*n*n),.02,.2):
        t=(1+lam)/3
        s=1-t
        Z=np.where(J==0,1,(-t/s)**J*(1-r/(t*w))) if w else np.zeros_like(r)
        ge(1.,np.abs(Z).max())
        D=l-w*w-2*w*np.vdot(Z,np.diag(E)).real
        ge(D,0)
        if lam==0:
            Z0=Z
            D0=D
        else:
            ge(2*lam,np.abs((1+lam)*Z-(1-lam)*Z0).max())
            ge((1+lam)*D,(1-lam)*D0)
        gt=q(C,t)-s**(n-1)*(p-t*l)
        qe=q(E,t)
        eq(qe,sum(val*(-lam)**sum(bits) for bits,val in V.items()))
        eq(gt,qe-s**(n-1)*normsq(E)+t*s**(n-1)*D)
        if lam<=1/(1200*n*n):ge(gt,G/2)
        if k%4==1:eq(gt,0.)
def constants():
    for n in (2,3,4,5,10,25,100):
        u=F(1,1200*n*n)
        theta=(1-u)*(1-u/2)**(n-1)
        assert theta-(4+960*n)*((1+u/2)**n-1)-120*n*u>F(1,2)
    for lam in (F(0),F(1,100),F(1,5)):
        z=(1+lam)/(2-lam)
        for j in range(100):
            assert 0<=(1+lam)*z**j-(1-lam)*F(1,2)**j<=2*lam
if __name__=='__main__':
    assert __debug__
    constants()
    print('rational endpoint checks passed')
    check_plane()
    print('plane identities, maximum discrepancy',m.worst)
    for n in (2,3,4):
        for k in range(24):
            example(n,k)
        print(n,'qutrits, 24 complex examples, cumulative worst discrepancy or negative slack',m.worst)
    assert m.worst<1e-11
    print('passed')
