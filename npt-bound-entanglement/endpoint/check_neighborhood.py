"""Independent finite regression tests for spin-neighborhood.md. Requires NumPy.

The proof is analytic. These checks evaluate the physical partial traces,
the quadratic kernel, the six compressions, and the signed trace contraction
on randomly chosen complex inputs. They do not prove uniformity.
"""
from itertools import product
from math import prod
import numpy as np

E=np.array([[0.,1.],[-1.,0.]])
rng=np.random.default_rng(33521179)
def rand(*s):return rng.normal(size=s)+1j*rng.normal(size=s)
def frame(n,r=2):return np.linalg.qr(rand(n,r))[0]
def adj(A):return A.conj().T
def tensor(W):
    Z=np.ones((1,1))
    for A in W:Z=np.kron(Z,A)
    return Z

def form(C,dims,side=False):
    R=C.reshape(tuple(dims)*2)
    k=len(dims)
    for i,d in enumerate(dims):
        X=np.moveaxis(R,(i,i+k),(-2,-1))
        D=X.trace(axis1=-2,axis2=-1)[...,None,None]*np.eye(d)
        R=np.moveaxis(D-.5*X if side else X-.5*D,(-2,-1),(i,i+k))
    return R.reshape(C.shape)

def q(C,dims):
    return np.vdot(C,form(C,dims)).real

def diag(A,dims):
    return np.block([[sum(form(np.outer(a[:,i],a[:,j].conj()),dims,True) for a in A)
                       for j in range(2)] for i in range(2)])

def H(A,B,dims):
    T=sum(a@adj(b) for a,b in zip(A,B))
    K=np.kron(np.eye(2),form(T,dims))
    return np.block([[diag(B,dims),-.5*K],[-.5*adj(K),diag(A,dims)]])

def pair(x,y):return np.r_[x.T.ravel(),y.T.ravel()]

def six():
    U=frame(2)
    for F in (np.eye(2),np.array([[1.,1.],[1.,-1.]])/np.sqrt(2),np.array([[1.,1.],[1j,-1j]])/np.sqrt(2)):
        a,b=(U@F).T
        yield a,b
        yield b,a

def check(dims,m):
    k=len(dims)
    n=prod(dims)
    d=dims[0]
    e=n//d
    h=prod(dims[m:])
    A0=frame(2**m)
    flip=tensor([E]*m)
    B0=flip@A0.conj()@E.T
    W=tensor([np.eye(j)[:,:2] for j in dims[:m]])
    s,t=frame(h,1),frame(h,1)
    A=np.kron(W@A0,s)
    B=np.kron(W@B0,t)
    C=A@adj(B)
    assert np.linalg.norm(C-np.kron(W@A0@E@A0.T@flip.T@adj(W),s@adj(t)))<1.e-10
    assert abs(q(C,dims))<1.e-10
    a=A.reshape(d,e,2)
    b=B.reshape(d,e,2)
    G=H(a[:2],b[:2],dims[1:])
    P=np.stack([pair(x,y) for x,y in zip(a[:2],b[:2])]).T
    assert np.linalg.norm(G@P)<1.e-10
    assert np.linalg.norm(G-adj(G))<1.e-10
    ev=np.linalg.eigvalsh(G)
    assert max(abs(ev[:2]))<1.e-10 and ev[2]>1.e-8,ev[:3]
    basis=list(six())
    def compress(K):
        T=K.reshape(2,e,2,e)
        return [np.einsum('i,iajb,j->ab',u.conj(),T,v) for u,v in basis]
    for R in compress(C[:2*e,:2*e]):
        assert abs(q(R,dims[1:]))<1.e-10
        if m>1:assert np.linalg.svd(R,compute_uv=False)[1]>1.e-8
        else:assert np.linalg.norm(R)<1.e-10
    x=A+.015*frame(n)
    y=B+.015*frame(n)
    Z=x@adj(y)
    a=x.reshape(d,e,2)
    b=y.reshape(d,e,2)
    K=Z[:2*e,:2*e]
    U=Z[2*e:,2*e:]
    G=H(a[:2],b[:2],dims[1:])
    off=sum(np.vdot(pair(f,g),G@pair(f,g)).real for f,g in zip(a[2:],b[2:]))
    core=q(K,(2,)+dims[1:])
    out=q(U,(d-2,)+dims[1:]) if d>2 else 0.
    assert abs(q(Z,dims)-core-off-out)<1.e-10
    assert abs(core-.5*sum(q(R,dims[1:]) for R in compress(K)))<1.e-10
    print('dims',dims,'active',m,'kernel',np.count_nonzero(abs(ev)<1.e-10),
          'gap %.8f'%ev[2],'split residual %.2e'%abs(q(Z,dims)-core-off-out),flush=True)

def check_external(h,j):
    # h external indices, j surviving qubits. Evaluate the cross term (9).
    k=h+j
    J=tensor([E]*k)
    L=frame(2**k);R=frame(2**k)
    T=(L@E@R.T-R@E@L.T)@J.T
    V=tensor([np.eye(3)[:,:2]]*h+[np.eye(2)]*j)
    F=tensor([np.eye(3)[:,2:]]*h+[np.eye(2)]*j)
    X=rand(2**j,2);Z=rand(2**j,2)
    Y=tensor([E]*j)@Z.conj()@E.T
    actual=np.vdot(F@X@adj(Y)@adj(F),form(V@T@adj(V),(3,)*h+(2,)*j))
    design=[u for u,v in six()]
    D=tensor([E]*h).T
    expected=0j
    det=lambda x,y:x@E@y
    for p in product(design,repeat=j):
        z=tensor([v.conj()[None,:] for v in p])
        Lz=(np.eye(2**h)[:,None,:,None]*z[None,:,None,:]).reshape(2**h,-1)
        l,r=Lz@L,Lz@R
        b=sum(D[y,x]*(det(l[x],r[y])-det(r[x],l[y])) for y,x in zip(*np.nonzero(D)))
        expected+=(-.5)**h * .5**j * det((z@X)[0],(z@Z)[0]).conjugate()*b
    assert abs(actual-expected)<1.e-10,(h,j,actual,expected)
    print('external',h,'surviving',j,'signed trace error %.2e'%abs(actual-expected))

if __name__=='__main__':
    for m in range(1,5):check((3,3,3,3),m)
    for dims,m in [((4,3,4),2),((4,4,4),3),((3,2,2,2,2),5),((3,2,3,3,2),2),
                   ((3,),1),((2,2,2),3)]:check(dims,m)
    for h in range(1,4):
        for j in range(3):check_external(h,j)
    print('all tests passed')
