"""Experimental Gram construction. Coordinates are HS-orthonormal."""
import numpy as np
from itertools import combinations_with_replacement as comb
from scipy import linalg as la
from scipy import sparse
from cqc import fourier
import sys

pairs=np.array(list(comb(range(9),2)))
i,j=pairs.T;dij=np.sqrt(1+(i!=j).astype(float))
quart=list(comb(range(9),4))
ind={t:k for k,t in enumerate(quart)}
p4=np.array([ind[tuple(sorted((*a,*b)))] for a in pairs for b in pairs])
W=sparse.csr_matrix((np.outer(dij,dij).ravel(),(p4,np.arange(len(p4)))),shape=(495,45**2))

def sq(m):return (m[...,i,j]+m[...,j,i])*(dij/2)
def symsq(R):
    return (R[i[:,None],i]*R[j[:,None],j]+R[i[:,None],j]*R[j[:,None],i])*np.outer(dij,dij)/2
def poly(x,y):
    return (W@(x[:,None,:,None]*y[None,:,None,:]).reshape(len(x)*len(y),-1).T).T
def matrices():
    F=fourier(3)
    H=np.zeros((9,3,3),complex)
    H[:3]=[np.diag(u) for u in np.eye(3)]
    for k in range(3):
        u,v=(k+1)%3,(k+2)%3
        H[3+k,u,v]=H[3+k,v,u]=1/np.sqrt(2)
        H[6+k,u,v]=1j/np.sqrt(2)
        H[6+k,v,u]=-1j/np.sqrt(2)
    C=np.array([[1,-1,0],[1,1,-2]])/np.sqrt([[2.],[6.]])
    D=np.array([np.diag(u) for u in C])
    E=F@D@F.conj().T
    J=lambda M:np.einsum('aij,bji->ab',H,M).real
    K=lambda D,E:np.array([sq(J(A@H@B)) for A in D for B in E])
    I=np.eye(3)[None,:,:]
    # S_C is a 2 x 2 matrix of quartic polynomials in S.
    center=poly(K(D,I),K(I,E))
    cross=poly(K(D,E),K(I,I))-center
    C0=poly(K(np.array([(d@e+e@d)/2 for d in D for e in E]),I),K(I,I))-center
    # rotate S to the R basis
    rot=symsq(J(F.conj().T@H@F))
    return H,C,D,E,cross,rot,C0

def cost(C,lam):
    u=C.T
    U=np.concatenate([u,-u/2,-u/2])
    v=(np.roll(u,-1,axis=0)-np.roll(u,-2,axis=0))/2
    V=np.concatenate([u*0,v,v])
    op=lambda y:y[:,:,None]*y[:,None,:]
    return (op(U[i]-U[j])+(1+2*lam)*(op(V[i])+op(V[j])))/2
def mask(C):
    w,U=np.linalg.eigh(cost(C,0))
    return (np.eye(45)[:,None,None,:]*U.transpose(0,2,1)[:,:,:,None])[w>1.e-8].reshape(-1,90)
def unpackcost(C,lam,A):
    G=cost(C,lam)
    return A@np.einsum('mi,mab->ambi',np.eye(45),G).reshape(90,90)@A.T

def orbit(A,rot,C,H):
    # common Weyl translations, inversion, and conjugation
    X=np.roll(np.eye(3),1,axis=0);Z=np.diag(fourier(3)[:,1]*np.sqrt(3))
    J=np.eye(3)[[0,2,1]]
    F=fourier(3)
    R=[]
    for G,cc in [(X,False),(Z,False),(J,False),(np.eye(3),True)]:
        B=G@(H.conj() if cc else H)@G.conj().T
        O=np.einsum('aij,bji->ab',H,B).real
        L=C@O[:3,:3]@C.T
        T=np.array([F@np.diag(u)@F.conj().T for u in C])
        M=np.einsum('aij,bji->ab',T,G@(T.conj() if cc else T)@G.conj().T).real
        R.append((A@np.kron(L,symsq(O))@A.T,A@np.kron(M,rot@symsq(O)@rot.T)@A.T))
    return R

def average(T,R,block):
    for (U,V),p in zip(R,[3,3,2,2]):
        if block=='diag':
            V=U
        Z=T
        for _ in range(p-1):
            T=U@T@V.T
            Z=Z+T
        T=Z/p
    return T

def invariant_basis(R,block):
    rng=np.random.default_rng(78231)
    m=len(R[0][0])
    rows=[]
    for _ in range(280):
        T=rng.normal(size=(m,m))
        if block=='diag':
            T=(T+T.T)/2
        rows.append(average(T,R,block).ravel())
    Q,R1,p=la.qr(np.stack(rows,axis=1),mode='economic',pivoting=True)
    k=np.sum(np.abs(np.diag(R1))>1.e-7)
    print(block,len(rows),k,flush=True)
    return Q[:,:k].T.reshape(k,m,m)

def image(T,A,B):
    U=(A.T@T@B).reshape(-1,2,45,2,45).transpose(0,1,3,2,4)
    return (W@U.reshape(-1,45**2).T).T.reshape(len(T),-1).T

def affine(T,A,B,target):
    M=image(T,A,B)
    U,s,V=la.svd(M,full_matrices=False)
    r=np.sum(s>1.e-7)
    T=T.reshape(len(T),-1)
    part=((U[:,:r].T@target/s[:r])@V[:r])@T
    null=V[r:]@T
    k=A.shape[0]
    print('affine',r,len(T)-r,la.norm(image(part[None,:].reshape(1,k,k),A,B)[:,0]-target),flush=True)
    return part.reshape(k,k),null

def run():
    H,C,D,E,cross,rot,C0=matrices()
    A=mask(C);B=A@np.kron(np.eye(2),rot)
    R=orbit(A,rot,C,H)
    k=len(A)
    print(k,'orth',[(round(la.norm(U@U.T-np.eye(k)),6),round(la.norm(V@V.T-np.eye(k)),6)) for U,V in R])
    T=invariant_basis(R,'cross')
    M,N=affine(T,A,B,cross.ravel())
    M0,_=affine(T,A,B,C0.ravel())
    G=invariant_basis(R,'diag')
    _,K=affine(G,A,A,np.zeros_like(cross.ravel()))
    J=C@np.eye(3)[[0,2,1]]@C.T
    P=symsq(np.einsum('aij,bji->ab',H,fourier(3)@H@fourier(3).conj().T).real)
    inv=A@np.kron(np.eye(2),P.T)@B.T
    print('inv',la.norm(inv@inv.T-np.eye(k)))
    np.savez('tmp/aff.npz',A=A,B=B,C=C,M=M,M0=M0,N=N,K=K,inv=inv)
    print([(lam,la.eigvalsh(unpackcost(C,lam,A))[0]) for lam in (0,1,3,4,5)])
if __name__=='__main__':run()
