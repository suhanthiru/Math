"""Recover a rational covariance certificate from the numerical search.
The certificate itself is checked without invoking this generator.
"""
from itertools import product
import json, math
import numpy as np
import scipy.linalg as la
from flint import fmpq_mat, fmpq
from sos_cov import matrices, pairs, dij, orbit, symsq

def raw():
    edges=[{i} for i in range(3)]+[set(range(3))-{i} for i in range(3)]*2
    rows=[]
    Q=np.array([[1,0],[0,1],[0,0]])
    for k,(i,j) in enumerate(pairs):
        a,*rest=sorted(edges[i]|edges[j])
        for l in rest:
            row=np.zeros((2,45),int);row[:,k]=Q[l]-Q[a]
            rows.append(row.ravel())
    return np.stack(rows)
def mon(s):return s[pairs[:,0]]*s[pairs[:,1]]
def num_mat(M,tol=5.e-8):
    err=np.max(np.abs(M-M.round()))
    if err>tol: raise RuntimeError(f'noninteger {err}')
    return M.round().astype(np.int64)
def coeffs_to_raw(A,C):
    scale=np.sqrt([1.]*3+[2.]*3+[6.]*3)
    T=A@np.kron(C[:,:2],np.diag(dij*mon(scale)))
    return T@la.pinv(raw())
def group(U,A,rot,C,H):
    gens=orbit(A,rot,C,H)
    iu=la.inv(U)
    ops=[(iu@Q@U,iu@R@U) for Q,R in gens]
    ops=[(num_mat(4*Q)/4,num_mat(4*R)/4) for Q,R in ops]
    group=[]
    for a,b,c,d in product(range(3),range(3),range(2),range(2)):
        def mk(n):
            mat=np.eye(60)
            for edge,power in zip(ops,(a,b,c,d)):
                if power:mat=mat@np.linalg.matrix_power(edge[n],power)
            return num_mat(4*mat)/4
        group.append((mk(0),mk(1)))
    return group
def bases(g,diag,rank):
    r=np.random.default_rng(3272)
    m=rank*3+40
    a=r.integers(0,60,size=(m,6))
    b=r.integers(0,60,size=(m,6))
    # Several small sparse integer generators per row, then a Reynolds sum.
    S=np.zeros((m,60,60))
    for L,R in g:
        if diag:R=L
        S+=np.einsum('nki,nkj->nij',L[a],R[b],optimize=True)
    if diag: S=S+S.transpose(0,2,1)
    S=num_mat(16*S).reshape(m,3600)
    _,R,p=la.qr(S.T,mode='economic',pivoting=True)
    if np.sum(abs(R.diagonal())>1.e-6)!=rank:raise ArithmeticError('invariant dimension')
    S=S[p[:rank]]
    # Normalize using a well-conditioned restriction. All rational rows are
    # recovered exactly, even if the selected columns change between systems.
    _,_,idx=la.qr(S,mode='economic',pivoting=True)
    E=S[:,idx[:rank]]
    W=la.solve(E.astype(float),S.astype(float))
    # In this representation small denominators usually suffice. Fallback
    # uses the full original generating set.
    M=np.rint(W*144)
    if la.norm(M-W*144)<1.e-4 and np.array_equal(E@M.astype(np.int64),144*S):
        S=M.astype(np.int64)
    return S.reshape(rank,60,60)

def fit(J,g,diag,rot,den=10**7,output_system=False):
    rank=66 if diag else 97
    DD=bases(g,diag,rank)
    coeff=la.lstsq(DD.reshape(rank,-1).T,J.ravel())[0]
    print('projection error',la.norm(coeff@DD.reshape(rank,-1)-J.ravel()),flush=True)
    gen=np.random.default_rng(13156)
    rows=[]
    A=raw()
    for _ in range(115):
        s=gen.integers(-2,3,9);d=gen.integers(-2,3,2);f=gen.integers(-2,3,2)
        x=A@np.kron(d,mon(s))
        y=x if diag else A@np.kron(f,mon(rot@s))
        eq=(x@DD)@y
        # The physical coefficients are dyadic on these samples (T scaled by 6).
        val=float(x@J@y)
        rows.append([int(i) for i in eq]+[fmpq(round(16*val),16)])
        if abs(16*val-round(16*val))>.02: raise ArithmeticError((val,16*val-round(16*val)))
    if output_system:
        return DD,rows,coeff
    R,r=fmpq_mat(rows).rref()
    print('rank',r,flush=True)
    pivots=[next(j for j in range(rank+1) if R[i,j]!=0) for i in range(r)]
    if rank in pivots:raise ArithmeticError('infeasible')
    z=[fmpq(round(den*t),den) for t in coeff]
    for i,j in enumerate(pivots):
        z[j]=R[i,rank]-sum(R[i,k]*z[k] for k in range(j+1,rank))
    denom=math.lcm(*(int(t.q) for t in z))
    num=np.array([int(t*denom) for t in z],dtype=object)@DD.reshape(rank,-1).astype(object)
    print('denom',denom,'error',la.norm(np.array(num/denom,float)-J.ravel()),flush=True)
    return num.reshape(60,60),denom

def sharp_fit(J,g,T):
    G,gd,u=fit(J[:60,:60],g,True,T,output_system=True)
    B,bd,v=fit(J[:60,60:],g,False,T,output_system=True)
    r1,r2=len(G),len(B);rank=r1+r2
    rows=[r[:-1]+[0]*r2+r[-1:] for r in gd]+[[0]*r1+r for r in bd]
    t0=np.array([0,1,1,-1,0,0,0,0,0])
    t1=np.array([4,1,1,1,1,1,0,0,0])
    h=raw()@np.kron([1,0],mon(t0+t1)-mon(t0)-mon(t1))
    for P in [B,B.transpose(0,2,1)]:
        mats=np.concatenate([G@h,P@h],axis=0).T
        rows.extend([r.tolist()+[0] for r in mats])
    # Column pivoting to make projection to the exact affine slice stable.
    Y=np.array([[float(o) for o in w] for w in rows])
    _,r,p=la.qr(Y[:,:-1]/(1+np.linalg.norm(Y[:,:-1],axis=1))[:,None],pivoting=True,mode='economic')
    R,r=fmpq_mat([[w[k] for k in p]+[w[-1]] for w in rows]).rref()
    pivots=[next(j for j in range(rank+1) if R[i,j]!=0) for i in range(r)]
    if rank in pivots:raise ArithmeticError('infeasible')
    print('sharp combined rank',r,flush=True)
    den=10**9
    z=[fmpq(round(den*t),den) for t in np.r_[u,v][p]]
    for i,j in enumerate(pivots):
        z[j]=R[i,rank]-sum(R[i,k]*z[k] for k in range(j+1,rank))
    denom=math.lcm(*(int(t.q) for t in z))
    num=np.array([int(t*denom) for t in z],dtype=object)[np.argsort(p)]
    def form(nums,gens):
        return (nums@gens.reshape(len(gens),-1).astype(object)).reshape(60,60)
    return form(num[:r1],G),form(num[r1:],B),denom

def main(label='1.0',outfile='tmp/recovered.json',coef='2'):
    H,C,D,E,cross,rot,C0=matrices()
    z=np.load('tmp/solvea'+label+'.npz')
    U=coeffs_to_raw(z['A'],C)
    g=group(U,z['A'],rot,C,H)
    big=la.block_diag(U,U)
    J=big.T@z['J']@big
    from cqc import fourier
    F=fourier(3)
    scale=np.sqrt([1.]*3+[2.]*3+[6.]*3)
    T=num_mat(6*np.einsum('aij,bji->ab',H,F.conj().T@H@F).real*scale[None,:]/scale[:,None])
    print(T,flush=True)
    if coef=='2':
        G,B,den=sharp_fit(J,g,T)
    else:
        G,u=fit(J[:60,:60],g,True,T)
        B,v=fit(J[:60,60:],g,False,T)
        den=math.lcm(u,v)
        G*=den//u; B*=den//v
    A=np.block([[G,B],[B.T,G]])
    print(den,la.eigvalsh(np.array(A/den,float))[:14])
    with open(outfile,'w') as o:
        json.dump(dict(coefficient=coef,denominator=den,diagonal=G.tolist(),cross=B.tolist()),o,separators=(',',':'))
        o.write('\n')
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',default='tmp/recovered.json')
    main(outfile=p.parse_args().out)
