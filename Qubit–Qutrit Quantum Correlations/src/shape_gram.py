"""Discovery SDP for the separated-scores result. The two primary
generators rotate the Q basis and reflect Q plus complex conjugation.
Both leave each R projector unchanged.
"""
from sos_cov import *
from rationalize import raw,coeffs_to_raw,mon,num_mat
import cvxpy as cp
import argparse
selectors=(pairs[:,1]>=3)
# The R features represent the off-diagonal part of the skew information.
def system():
    H,C,D,E,K,rot,C0=matrices()
    A=mask(C)
    B=np.eye(45)[selectors]@rot
    X=np.roll(np.eye(3),1,axis=0)
    J=np.eye(3)[[0,2,1]]
    gens=[]
    for G,cc in [(X,False),(J,True)]:
        T=G@(H.conj() if cc else H)@G.conj().T
        O=np.einsum('aij,bji->ab',H,T).real
        L=C@O[:3,:3]@C.T
        Y=symsq(O)
        gens.append((A@np.kron(L,Y)@A.T,B@Y@B.T))
    # Under reflection, fix the +1 space in each copy of the
    # two-dimensional representation. Get the other vector by rotation.
    def split(R,S):
        one=np.eye(len(R))
        P=(R+R.T+one)/3.
        pl=(one+S)/2
        def vectors(Y):
            l,U=la.eigh(Y)
            return U[:,l>.5]
        T=vectors((one-P)@pl)
        blocks=[vectors(P@pl),vectors(P@(one-pl)),T,(2*R+one)@T/np.sqrt(3.)]
        Y=np.column_stack(blocks)
        if la.norm(Y@Y.T-one)>1.e-7:raise ArithmeticError('group')
        return blocks
    M,N=map(lambda x:split(*x),zip(*gens))
    return (H,C,D,E,K,rot,C0),A,B,M,N,gens

def matbasis(M,N,sym):
    r=len(M[0]);s=len(N[0])
    w=[]
    for k in range(3):
        S=np.einsum('ia,jb->abij',M[k],N[k],optimize=True)
        if k==2:S+=np.einsum('ia,jb->abij',M[k+1],N[k+1],optimize=True)
        if sym:
            S=(S+S.swapaxes(-2,-1))*.5
            S=S[np.triu_indices(S.shape[0])]
        w.append(S.reshape(-1,r,s))
    return np.concatenate(w)
def represent(A,B,G):
    m,n=len(A),len(B)
    p,q=A.shape[1]//45,B.shape[1]//45
    def parts(D):
        U=(A.T@D@B).reshape(-1,p,45,q,45).transpose(0,1,3,2,4)
        return (W@U.reshape(-1,45**2).T).T.reshape(len(D),-1).T
    return np.hstack([parts(G[j:j+75]) for j in range(0,len(G),75)])
def space(A,B,G):
    T=represent(A,B,G)
    U,s,V=la.svd(T,full_matrices=False)
    r=sum(s>1.e-7)
    print('space',len(G),r,flush=True)
    def put(A):return (A@G.reshape(len(G),-1)).reshape(*A.shape[:-1],*G.shape[1:])
    def inv(y):
        sol=(U[:,:r].T@y/s[:r])@V[:r]
        if la.norm(T@sol-y)>1.e-7:raise ArithmeticError(('span',la.norm(T@sol-y)))
        return put(sol)
    return inv,put(V[r:])

def run(t=.2,weight=.215,lost=0.,name='sh',fac=2/3.,solver='CLARABEL'):
    (H,C,D,E,K,rot,C0),A,B,M,N,gens=system()
    V=unpackcost(C,0.,A)
    L=unpackcost(C,1.,A)-V
    f=np.array([-1.,t,1.])
    v1=np.array([0.,1.,0.])
    def skew(F):
        g=(np.roll(F,1)-np.roll(F,-1))**2
        u=np.r_[np.zeros(3),g,g]
        return np.diag((u[i]+u[j])[selectors]/4)
    LF=skew(f)-lost*skew(v1)
    if lost<0:LF=(1+lost)*skew(f)
    inv,nG=space(A,A,matbasis(M,M,True))
    inv,nH=space(B,B,matbasis(N,N,True))
    inv,nB=space(A,B,matbasis(M,N,False))
    target=-np.einsum('ijf,j->if',((1.-fac/2)*C0+(fac/2)*K).reshape(2,2,-1),C@f)
    X=inv(target.ravel())
    print('dimensions',[(q.shape[1],r.shape[1]) for q,r in zip(M,N)],flush=True)
    r=cp.Variable()
    s=cp.Variable()
    def gen(P):
        return cp.reshape(cp.Variable(len(P))@P.reshape(len(P),-1),P.shape[1:],order='C')
    G=(r-1)*V+fac*L+gen(nG)
    T=fac*LF+gen(nH)
    Y=X+gen(nB)
    obj=cp.Minimize(r) if weight==0. else cp.Maximize(s)
    cons=[s==0] if weight==0. else [r==1/weight]
    for q,h in list(zip(M,N))[:3]:
        a=q.T@G@q;b=h.T@T@h;c=q.T@Y@h
        Z=cp.bmat([[a,c],[c.T,b]])
        cons.append(Z >> s*np.eye(Z.shape[0]))
    p=cp.Problem(obj,cons)
    p.solve(solver=solver)
    print('status',p.status,'r',r.value,'weight',1/r.value,'slack',s.value,flush=True)
    H1=np.block([[G.value,Y.value],[Y.value.T,T.value]])
    print('eigs',la.eigvalsh(H1)[:8],flush=True)
    np.savez('tmp/'+name+'.npz',J=H1,mid=t,weight=weight,lost=lost)
if __name__=='__main__':
    ps=argparse.ArgumentParser()
    ps.add_argument('--mid',type=float,default=.2)
    ps.add_argument('--weight',type=float,default=.215)
    ps.add_argument('--lost',type=float,default=0.)
    ps.add_argument('--name',default='sh')
    ps.add_argument('--solver',default='CLARABEL')
    a=ps.parse_args()
    run(a.mid,a.weight,a.lost,a.name,solver=a.solver)
