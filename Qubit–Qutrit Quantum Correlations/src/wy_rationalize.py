"""Project the floating split covariance decomposition onto an exact affine
space. Inputs for discovery only. The integer verifiers need only the JSON.
"""
from rationalize import raw, mon, num_mat, coeffs_to_raw, group, bases, fit
from sos_cov import matrices
from cqc import fourier
import numpy as np
from flint import fmpq_mat,fmpq
from scipy import linalg as la
from pathlib import Path
import math,json,argparse

def sparse_basis(G,c,r):
    # RREF in natural raw feature order keeps denominators small.
    M=G.reshape(len(G),-1)
    idx=np.flatnonzero(np.any(M,axis=0))
    R,n=fmpq_mat(M[:,idx].tolist()).rref()
    assert n==len(G)
    d=math.lcm(*(int(R[i,j].q) for i in range(n) for j in range(len(idx))))
    print('invariant sparse denominator',d,flush=True)
    X=np.zeros_like(M)
    X[:,idx]=np.array([[int(R[i,j]*d) for j in range(len(idx))] for i in range(n)])
    pick=[];k=0
    for row in X:
        while not row[k]:k+=1
        pick.append(k);k+=1
    P=M[:,pick]
    if not np.array_equal(P@X,M*d):raise ArithmeticError('basis')
    A=np.array([w[:-1] for w in r])
    E=la.solve(P.astype(float),A.astype(float).T*d).T
    U=num_mat(E,tol=1.e-5)
    if not np.array_equal(U@P.T,A*d):raise ArithmeticError('constraint')
    return X.reshape(G.shape),c@P/d,[u.tolist()+[w[-1]] for u,w in zip(U,r)]

def syst():
    H,C,D,E,cross,rot,C0=matrices()
    data=np.load('tmp/wybase.npz')
    A=data['A']
    U=coeffs_to_raw(A,C)
    TT=la.block_diag(U,U)
    V,L=TT.T@data['J']@TT
    g=group(U,A,rot,C,H)
    F=fourier(3)
    scale=np.sqrt([1.]*3+[2.]*3+[6.]*3)
    T=num_mat(6*np.einsum('aij,bji->ab',H,F.conj().T@H@F).real*scale[None,:]/scale[:,None])
    G,g0,cg=fit(V[:60,:60]/float(data['r']),g,True,T,output_system=True)
    B,b0,cb=fit(V[:60,60:]+L[:60,60:],g,False,T,output_system=True)
    H,h0,ch=fit(L[:60,:60],g,True,T,output_system=True)
    cz=la.lstsq(B.reshape(len(B),-1).T,L[:60,60:].ravel())[0]
    assert np.array_equal(G,H)
    H,ch,h0=sparse_basis(H,ch,h0)
    G,cg,g0=sparse_basis(G,cg,g0)
    _,cz,_=sparse_basis(B,cz,b0)
    B,cb,b0=sparse_basis(B,cb,b0)
    gk,bk=len(G),len(B)
    zG,zB=[0]*gk,[0]*bk
    # Coordinates G,Vcross,H,Lcross. Vcross + Lcross represents -(C+K).
    coeff=np.r_[cg,cb-cz,ch,cz]
    rows=[r[:-1]+zB+zG+zB+r[-1:] for r in g0]+[zG+zB+r[:-1]+zB+r[-1:] for r in h0]
    rows.extend([zG+r[:-1]+zG+r for r in b0])
    def add(Ga,Gb,Ba,Bb,first):
        X=np.hstack([(G@Ga).T,(B@Ba).T])
        Y=np.hstack([(G@Gb).T,(B.transpose(0,2,1)@Bb).T])
        Z=np.vstack((X,Y))
        O=np.zeros_like(Z)
        m=np.hstack((Z,O) if first else (O,Z))
        rows.extend([r.tolist()+[0] for r in m if np.any(r)])
    # Each extremal rare-outcome ray contributes two nulls in the
    # ordinary variance form and one in the skew form.
    s0=np.array([0,1,1,-1,0,0,0,0,0])
    def rare(a,b):
        t=np.array([a,0,0,0,b,b,0,0,0])
        return raw()@np.kron([1,0],mon(s0+t)-mon(t)-mon(s0))
    for a,b in [(1,0),(0,1)]:
        h=rare(a,b);k=rare(a+2*b,a-b)
        add(6*h,2*k,3*k,3*h,True)
    h=rare(0,1)
    add(h,h,h,h,False)
    # The skew form vanishes on commuting pairs: two diagonal entries,
    # or a diagonal entry and the opposite edge with equal endpoint scores.
    zero=np.zeros_like(h)
    for i in range(3):
        for u in (0,3,6):
            s=np.eye(9,dtype=int)[i]+np.eye(9,dtype=int)[(i+1)%3 if u==0 else i+u]
            d=np.eye(3,dtype=int)[i]
            v=raw()@np.kron((d-d[-1])[:2],mon(s))
            add(v,v,zero,zero,False)
            add(zero,zero,v,v,False)
    return G,B,coeff,rows
def reduce(rows,n):
    p=np.arange(n)
    R,r=fmpq_mat([[w[k] for k in p]+[w[-1]] for w in rows]).rref()
    pivots=[next(j for j in range(n+1) if R[i,j]!=0) for i in range(r)]
    if n in pivots:raise ArithmeticError('infeasible linear system')
    print('affine rank',r,'of',n,flush=True)
    return p,R,pivots

def solve_system():
    G,B,c,rows=syst()
    n=len(c)
    p,R,piv=reduce(rows,n)
    # Smallest Euclidean change of coefficients before rationalization.
    A=np.array([[float(R[i,j]) for j in range(n+1)] for i in range(len(piv))])
    f=c[p]+la.lstsq(A[:,:n],A[:,n]-A[:,:n]@c[p])[0]
    print('change',la.norm(f-c[p]),flush=True)
    return G,B,p,R,piv,f

def main(out,den=10**9,system=None):
    G,B,p,R,piv,f=solve_system() if system is None else system
    n=len(f)
    z=[fmpq(round(den*t),den) for t in f]
    for i,j in enumerate(piv):
        z[j]=R[i,n]-sum(R[i,k]*z[k] for k in range(j+1,n))
    denominator=math.lcm(*(int(x.q) for x in z))
    coeff=np.array([int(x*denominator) for x in z],dtype=object)[np.argsort(p)]
    def form(x,V):
        return (x@V.reshape(len(V),-1).astype(object)).reshape(60,60)
    m=len(G)
    q=n//2
    V=form(coeff[:m],G);W=form(coeff[m:q],B)
    L=form(coeff[q:q+m],G);Z=form(coeff[q+m:],B)
    J=np.block([[6*V,3*W],[3*W.T,2*V]])
    K=np.block([[L,Z],[Z.T,L]])
    print('denominator',denominator)
    for x in [J,K]:
        w=la.eigvalsh(np.array(x/denominator,float))
        print('least',w[0],'rank',sum(w>1.e-10),'first positives',w[w>1.e-10][:4],flush=True)
        if w[0]<-1.e-10:raise ArithmeticError('negative candidate')
    Path(out).write_text(json.dumps(dict(denominator=denominator,V=V.tolist(),W=W.tolist(),
        L=L.tolist(),Z=Z.tolist()),separators=(',',':'))+'\n')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--out',default='tmp/wy.json')
    ap.add_argument('--precision',type=int,default=10**9)
    opts=ap.parse_args()
    main(opts.out,opts.precision)
