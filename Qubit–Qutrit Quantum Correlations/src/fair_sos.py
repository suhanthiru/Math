"""Quadratic implication for one fair marginal in the Simpson comparison.
Coordinates in R. Use a fixed F shape and both Q directions together.
"""
import numpy as np, cvxpy as cp
from scipy.linalg import block_diag
from math import sqrt
I=np.eye(3)
ii=np.arange(3)
jj=(ii+1)%3
kk=(ii+2)%3
def off(a):
    m=np.zeros((3,3),complex)
    m[jj,kk]=a
    return m+m.conj().T
D=[off(1),off(1j)]
A=[np.diag(x) for x in I]+[off(x*c) for c in [1,1j] for x in I]
P=[np.diag([1,-1,0]),np.diag([0,1,-1])]
def mul(H):
    S=np.array(A)
    return np.einsum('aij,bjk,ki->ab',S,S,H).real
def skew(D):
    V=np.array(A)
    return V@D-D@V
def cost(L,M):
    return np.einsum('aij,bij->ab',L,M.conj()).real/3
def sym(M):
    return (M+M.T)/2
def var(t,a,hyb=False,d=None,name=None,solver='CLARABEL',mode='simple'):
    F=np.diag([-1,t,1])
    G=skew(F)
    J=np.eye(9)[3:]
    B=cost(G,G)
    k=cp.Variable()
    r=cp.Variable(3)
    pn=[sym(mul(x)) for x in D]
    u=cp.Variable(2)
    v=cp.Variable(2)
    if d is not None:L=[off(np.exp(1j*d))]
    else:L=D
    if len(L)==1:Z=[u[0]*pn[0]+u[1]*pn[1]]
    else:Z=[u[0]*pn[0],-u[0]*pn[0]]
    if len(L)==2:
        Z[1]=u[1]*pn[0]
        t0=cp.Variable(2);Z[0]+=t0[0]*pn[1];Z[1]+=t0[1]*pn[1]
    H=(k*mul(np.eye(3))+sum(r[i]*mul(np.diag(I[i])) for i in range(3)))
    R=[[cost(skew(e),skew(w)) for w in L] for e in L]
    cons=[cp.sum(r)==0]
    for i in range(len(L)):R[i][i]=R[i][i]+H+Z[i]
    if len(L)==2:
        tt=cp.Variable(2)
        U=cp.Variable((9,9))
        Y=tt[0]*pn[0]+tt[1]*pn[1]+U-U.T
        R[0][1]=R[0][1]+Y
        R[1][0]=R[1][0]+Y.T
    M=cp.bmat(R)
    Bx=[]
    S=cp.Variable((len(L),2))
    for i,e in enumerate(L):
        b=cost(skew(e),G)-sym(mul((e@F+F@e)/2))+S[i,0]*pn[0]+S[i,1]*pn[1]
        V=cp.Variable((6,6))
        c=cp.vstack([b[:3,3:]+b[3:,:3].T,b[3:,3:]+V-V.T])
        Bx.append(c)
    N=cp.vstack(Bx)
    W=cp.bmat([[M,N],[N.T,B[3:,3:]]])
    cons.append(W >> 0)
    obj=k+a*sqrt(2/3)*cp.norm(r)
    pp=cp.Problem(cp.Minimize(obj),cons)
    try:pp.solve(solver=solver)
    except Exception as exc:
        print('failure',t,exc,flush=True);return
    if W.value is None: print('infeasible',t,flush=True);return
    print(t,a,d,round(float(obj.value),8),round(float(k.value),8),np.round(r.value,4),np.round(S.value,3).tolist(),flush=True)
    return pp
if __name__=='__main__':
    for t in (.0,.2,.4,.6,.8,.9,.98,.999):
        for d in (None,):
            for a in [.0,.54]:var(t,a,d=d)
