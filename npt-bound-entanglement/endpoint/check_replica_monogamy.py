"""Small controls for replica-monogamy.md. NumPy and Python integers."""
from fractions import Fraction as F
from itertools import product
from math import prod
import numpy as np
from check_conditional import project, tests
from check_adaptive import frame, norm2, z
from check_mixed_wedge import mix

worst=0.
def equal(x,y):
    global worst
    worst=max(worst,float(np.max(abs(x-y))))
def ge(x,y):
    global worst
    worst=max(worst,float(y-x))
def gram(x):
    return x@x.conj().T

def coeff(n):
    b=F(1)
    for m in range(2,n):
        a=max(F(5*m,138),1-3*F(2,3)**m,F(m-6,3))
        if m>=9:assert a==F(m-6,3)
        b*=a/(m-1)
    return b,2*b/(3*2**n)

def filters(X,dims):
    A=X.reshape(dims+(2,))/np.sqrt(2)
    total=0.
    n=len(dims)
    psi=(np.outer(X[:,0],X[:,1])-np.outer(X[:,1],X[:,0])).reshape(dims*2)/np.sqrt(2)
    sp=0.
    w=0.
    for i,d in enumerate(dims):
        v=np.moveaxis(A,[i,n],[0,1]).reshape(d,2,-1)
        p,U=np.linalg.eigh(gram(v.reshape(d,-1)))
        D=(U[:,::-1].conj().T@v.reshape(d,-1)).reshape(v.shape)
        p=p[::-1]
        ell=np.ones(d)
        if p[0]>.5:
            ell[0]=1/np.sqrt(2*p[0])
            ell[1:]=1/ell[0]
        ge(1.,max(2*ell**2*p))
        H=gram(D.reshape(d*2,-1))
        H0=np.kron(np.diag(p),np.eye(2))
        S=np.kron(np.diag(ell),np.eye(2))
        G=np.vdot(H,S@(H-H0)@S).real
        delta=norm2(H)-norm2(p)
        ge(G,delta)
        if delta>0:total+=G
        s=norm2((psi+psi.swapaxes(i,n+i))*.5)
        sp+=s
        equal(s,.5-delta)
        t=(psi-psi.swapaxes(i,n+i))*.5
        for j in range(n):
            if j!=i:t=(t+t.swapaxes(j,n+j))*.5
        w+=norm2(t)
        if d==3 and all(k==3 for k in dims):
            equal(norm2(t),4*mix(X/np.sqrt(2),X/np.sqrt(2),dims,i)[1])
    ge(.5,total)
    ge(sp,(n-1)/2)
    ge(w,2.**(2-n))

def direct(X,n):
    A=(X/np.sqrt(2)).reshape((3,)*n+(2,))
    ts,R,_=tests(X,n)
    r=0.
    b,c=map(float,coeff(n))
    for i in range(n):
        u=np.moveaxis(A,i,0).reshape(3,-1)
        tensor=np.einsum('i,j,k->ijk',*u)
        T=(project(tensor,1,0,True)*np.sqrt(6.)).reshape(((3,)*(n-1)+(2,))*3)
        for j in range(n-1):
            T=(T+T.swapaxes(j,j+n))*.5
        V=T.reshape(-1,2*3**(n-1))
        singular=np.linalg.eigvalsh(V.conj().T@V)
        equal(singular[:-3],0.)
        f,w,t=mix(A.reshape(-1,2),A.reshape(-1,2),(3,)*n,i)
        equal(f,3*norm2(T))
        ge(f,w*t)
        full=T
        for j in range(n-1):full=project(full,n,j)
        equal(norm2(full),0.)
        single=0.
        for j in range(n-1):
            Y=T
            for k in range(n-1):
                if k!=j:Y=project(Y,n,k)
            single+=norm2(Y)
        ge(single,b*norm2(T))
        r+=single*2
    equal(r,R)
    ge(R,c*ts)

def swap_decoder(r):
    # Two distinct X sites matched to the same Y site.
    X=frame(9,r).T.reshape(r,3,3)
    Y=frame(6,r).T.reshape(r,3,2)
    p=abs(z(r))**2
    p/=sum(p)
    T=np.einsum('a,aij,akl->ijkl',np.sqrt(p),X,Y)
    M=np.einsum('aik,bjk->abij',Y,Y.conj())/r
    ge(np.linalg.eigvalsh(M.transpose(0,2,1,3).reshape(3*r,3*r))[0],0.)
    ge(1.,np.linalg.eigvalsh(np.einsum('aaij->ij',M))[-1])
    q=0.
    for h in (0,1):
        V=X.swapaxes(1+h,1)*np.sqrt(p)[:,None,None]
        y=np.einsum('aik,baji,bjk',V.conj(),M.swapaxes(2,3),V).real
        f=np.vdot(T,T.swapaxes(h,2)).real
        equal(y*r,f)
        q+=max(0.,-f)
    ge(r*(r-1),q)

def exact():
    # Local qubit isometry, scaled by sqrt(6).
    E=np.array([[0,1],[-1,0]],dtype=np.int64)
    I=np.eye(2,dtype=np.int64)
    J=np.einsum('ac,bd->abcd',E,I)+np.einsum('bc,ad->abcd',E,I)
    assert np.array_equal(J.reshape(8,2).T@J.reshape(8,2),6*I)
    for k,h in product(range(2),repeat=2):
        u=J[...,k].reshape(4,2)
        v=J[...,h].reshape(4,2)
        assert np.array_equal(u.T@v,2*(2*(k==h)*I-np.outer(I[k],I[h])))
    # Triple qutrit relation on the subspace symmetric in slots 1,2.
    Q=np.eye(27,dtype=np.int64).reshape((3,)*6)
    U=(Q+Q.swapaxes(0,1)).reshape(27,27)
    phi=np.outer(np.eye(3,dtype=np.int64).ravel(),np.eye(3,dtype=np.int64).ravel())
    R=np.kron(np.eye(3,dtype=np.int64),phi).reshape((3,)*6)
    H=(R+R.swapaxes(0,1).swapaxes(3,4)).reshape(27,27)
    assert np.array_equal(H@H@U,4*H@U)
    assert np.array_equal(H@U,U@H)
    assert F(8*16,10)==F(64,5)
    assert F(1,1)/(1+F(64,5))==F(5,69)
    assert coeff(4)==(F(5,1242),F(5,29808))
    for n in (2,3,4,5,6,8,10,20):
        print('n',n,'b(n-1), coefficient',*coeff(n))

if __name__=='__main__':
    assert __debug__
    exact()
    for r in (1,2,3):
        for _ in range(12):swap_decoder(r)
    k=0
    for dims in ((2,2),(3,3),(3,3,3),(3,3,3,3),(3,)*5,(2,4,3,2),(4,5,2)):
        for h in range(6):
            n=len(dims)
            X=frame(prod(dims))
            if h<=1:
                U=np.kron(frame(dims[0]),frame(prod(dims[1:]),1))
                X=np.linalg.qr(U+h*1.e-3*X)[0]
            filters(X,dims)
            if dims==(3,)*n and n<=4:direct(X,n)
            k+=1
    print('decoder tests',36,'plane tests',k,'triple tests',18,'largest discrepancy',worst)
    assert worst<1.e-11
    print('passed')
