"""Search for a sharp weighted Fisher bound by splitting the covariance
tensor into a variance contribution and a skew-information contribution.
Exploratory SDP only. Run sos_cov.py before this script.
"""
from sos_cov import matrices,orbit,unpackcost,image,average,invariant_basis
import numpy as np
import scipy.linalg as la
import cvxpy as cp

def blocks(R):
    rng=np.random.default_rng(132)
    ops=[la.block_diag(*t) for t in R]
    random_op=sum(rng.normal()*ops[i]@ops[j]@ops[l]
                 for i in range(4) for j in range(4) for l in range(4))
    v,V=la.eigh(random_op+random_op.T)
    return [V[:,v.round(7)==t] for t in np.unique(v.round(7))]

def put(X,Y):
    return np.block([[X,Y],[Y.T,X]])

def build(split=True,theta=1/np.sqrt(3)):
    H,C,D,E,cross,rot,C0=matrices()
    N=np.load('tmp/aff.npz')
    A=N['A'];B=N['B'];R=orbit(A,rot,C,H)
    M=N['M']+N['M0'];N0=N['N'];K=N['K'];k=len(A)
    bs=blocks(R)
    print([r.shape[1] for r in bs],len(N0),len(K),flush=True)
    V=unpackcost(C,0.,A)
    L=unpackcost(C,1.,A)-V
    L=(L+L.T)/2
    t=cp.Variable()
    r=cp.Variable()
    con=[]
    x=cp.Variable(len(N0))
    def matrix_var(B,x):
        return cp.reshape(B.reshape(len(B),-1).T@x,(k,k),order='C')
    O=-M+matrix_var(N0,x)
    def add(A1,A2,A3,S):
        GG=cp.bmat([[A1,A2],[A2.T,A3]])
        for U in bs:con.append(U.T@GG@U >> t*(U.T@S@U))
    if split:
        U=invariant_basis(R,'cross')
        # Only the invariant bilinear forms on the support of the skew Gram.
        _,Q=np.linalg.eigh(L)
        a=Q[:,la.eigvalsh(L)>1.e-8];P=a@a.T
        N1=P@U@P
        _,s,b=la.svd(N1.reshape(len(N1),-1),full_matrices=False)
        N1=b[s>1.e-7].reshape(-1,k,k)
        print('skew features',a.shape,len(N1),flush=True)
        y=cp.Variable(len(N1))
        Z=matrix_var(N1,y)
        def diag(M):
            return M+matrix_var(K,cp.Variable(len(K)))
        W=diag(r*V)
        first=cp.bmat([[W,O-Z],[(O-Z).T,W]])
        add(W,O-Z,W,np.eye(2*k))
        # Skew diagonal allowed a null adjustment.
        d=P@K.reshape(-1,k,k)@P
        J=K.reshape(-1,k,k)-d
        a0=la.null_space(J.reshape(len(K),-1).T,rcond=1.e-8)
        if a0.size:
            W=L+matrix_var(a0.T@K,cp.Variable(a0.shape[1]))
        else:
            W=cp.Constant(L)
        second=cp.bmat([[W,Z],[Z.T,W]])
        add(W,Z,W,la.block_diag(P,P))
        con.append(t>=0)
        obj=cp.Minimize(r)
    else:
        Y=matrix_var(K,cp.Variable(len(K)))
        Z=matrix_var(K,cp.Variable(len(K)))
        add(2*theta*V+L+Y,O,(2/3/theta)*V+L+Z,np.eye(k*2))
        obj=cp.Maximize(t)
    prob=cp.Problem(obj,con)
    opt=prob.solve(solver='CLARABEL')
    if split:
        J=np.array([first.value,second.value])
        np.savez('tmp/wybase.npz',A=A,J=J,r=r.value)
        for mat in J:
            print(np.round(la.eigvalsh(mat)[:55],7))
    print('split',split,'theta',theta,'opt',opt,'status',prob.status,flush=True)

if __name__=='__main__':
    build(False)
    build(False,.2)
    build(True)
