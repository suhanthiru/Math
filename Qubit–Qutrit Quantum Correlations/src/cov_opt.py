"""Solve the symmetry-reduced real SOS search. No proof relies on solver status."""
import numpy as np
import scipy.linalg as la
import cvxpy as cp
from sos_cov import matrices,orbit,unpackcost,image
def build(lam,co,a=None):
    H,C,D,E,cross,rot,C0=matrices()
    N=np.load('tmp/aff.npz')
    A=N['A'];B=N['B'];R=orbit(A,rot,C,H)
    M=N['M'];N0=N['N'];K=N['K'];k=len(A)
    if a is not None:
        M=a*M+(1+a)*N['M0']/2
        cross=a*cross+(1+a)*C0/2
    rng=np.random.default_rng(132)
    ops=[la.block_diag(*t) for t in R]
    random_op=sum(rng.normal()*ops[i]@ops[j]@ops[l]
                 for i in range(4) for j in range(4) for l in range(4))
    v,V=la.eigh(random_op+random_op.T)
    blocks=[V[:,v.round(7)==t] for t in np.unique(v.round(7))]
    G=np.zeros((len(N0)+len(K)+1,2*k,2*k))
    G[0]=np.block([[co*unpackcost(C,lam,A),-M],[-M.T,co*unpackcost(C,lam,A)]])
    G[1:1+len(N0),:k,k:]=N0.reshape(-1,k,k)
    G[1:1+len(N0),k:,:k]=N0.reshape(-1,k,k).transpose(0,2,1)
    G[-len(K):,:k,:k]=K.reshape(-1,k,k)
    G[-len(K):,k:,k:]=K.reshape(-1,k,k)
    D0=unpackcost(C,lam,A)
    T=la.inv(la.cholesky(la.block_diag(D0,D0),lower=True))
    # A symmetric congruence leaves the blocks unchanged
    w,U=la.eigh(la.block_diag(D0,D0))
    U=(U/np.sqrt(w))@U.T
    GG=U@G@U
    x=cp.Variable(len(G)-1)
    t=cp.Variable()
    con=[]
    for V in blocks:
        T=V.T@GG@V
        m=len(T[0])
        A0=T[0]+cp.reshape(T[1:].reshape(len(G)-1,-1).T@x,(m,m),order='C')
        con.append(A0-t*np.eye(m)>>0)
    prob=cp.Problem(cp.Maximize(t),con)
    opt=prob.solve(solver='CLARABEL')
    print(a,lam,co,opt,prob.status,flush=True)
    J=G[0]+np.tensordot(x.value,G[1:],axes=1)
    w=la.eigvalsh(J)
    print(w[0],la.norm(image(J[:k,k:][None,:,:],A,B)[:,0]+cross.ravel()),flush=True)
    np.savez('tmp/solve'+str(lam if a is None else 'a'+str(a))+'.npz',A=A,B=B,J=J,co=co,lam=lam)
if __name__=='__main__':
    build(2.5,1,1)
    build(2.,1,1.0)
