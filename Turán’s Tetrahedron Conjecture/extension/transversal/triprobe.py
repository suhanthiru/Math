"""Test exchangeable flag inequalities for transversal complete partitions."""
from tri import *
from lp import mv
import numpy as np
from scipy import sparse
import clarabel as cb
def stats(A,x):
    def avg(t,fn):
        return round(sum(float(v)*x[j] for j,v in A.average(t,fn).items()),10)
    log('mono',avg((3,0,0),lambda g:int(bool(g&8))),'cross',avg((2,1,0),lambda g:int(bool(g&8))),'mixed',avg((3,0,0),lambda g:int(g&7 not in (0,7))))
    for t in A.tops:
        i,j=A.bnd[t];y=x[i:j]
        log(t,'active',sum(y>1.e-7),sorted([(round(float(w),6),g) for w,g in zip(y,A.gs[t])],reverse=True)[:6])
def model(tag):
    A=Tri(tops(tag))
    constraints=list(A.conditions())
    orders=[(0,2),(1,1),(2,1),(3,1),(1,2)]
    if '6' in tag and 'q' not in tag:orders+=[(0,3),(2,2),(4,1)]
    if 'q' in tag:orders+=[(4,1)]
    G=list(A.flags(orders))
    return A,constraints,G
def make(A,eq,G):
    E=mv([s for s,b,m in eq],A.n)
    b=np.array([b for s,b,m in eq],float)
    cost=mv([A.objective()],A.n).toarray().ravel()
    mats=[];sizes=[]
    for kind,keys,D in G:
        m=len(keys)
        j,i=np.tril_indices(m)
        V=mv([D[keys[x],keys[y]] for x,y in zip(i,j)],A.n)
        K=sparse.diags(np.where(i==j,1.,np.sqrt(2.)))@V
        mats.append(-K);sizes.append(m)
    log('rules',E.shape,E.nnz,'blocks',len(sizes),sizes)
    return E,b,cost,mats,sizes
def solve(tag):
    A,eq,G=model(tag)
    E,b,c,mats,sizes=make(A,eq,G)
    U=sparse.vstack([E,-sparse.eye(A.n),*mats],format='csc')
    d=np.r_[b,np.zeros(U.shape[0]-len(b))]
    cones=[cb.ZeroConeT(E.shape[0]),cb.NonnegativeConeT(A.n)]+[cb.PSDTriangleConeT(k) for k in sizes]
    s=cb.DefaultSettings()
    s.max_threads=2;s.verbose=True
    s.tol_gap_abs=s.tol_gap_rel=s.tol_feas=1e-9
    sol=cb.DefaultSolver(sparse.csc_matrix((A.n,A.n)),-c,U,d,cones,s).solve()
    x=np.asarray(sol.x)
    log('answer',sol.status,-sol.obj_val,-sol.obj_val_dual)
    stats(A,x)
    np.savez('trisol'+tag+'.npz',x=x,z=sol.z)
if __name__=='__main__':solve(sys.argv[1] if len(sys.argv)>1 else '4')
