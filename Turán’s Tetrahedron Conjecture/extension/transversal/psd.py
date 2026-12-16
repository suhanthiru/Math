"""Generate exact conditional moments of flags on the two sampled classes."""
from hosts import *
def flags(A,orders=None):
    if orders is None:orders=[(1,1),(2,1),(3,1),(0,2),(1,2)]
    for k,s in orders:
        for b in range(k//2+1):
            a=k-b
            ex=[(l,s-l) for l in range(s+1) if list(A.views(a+2*l,b+2*(s-l)))]
            if len(ex)==0:continue
            assert all(next(A.views(a+l+m,b+2*s-l-m),None) for l,d in ex for m,e in ex)
            block=defaultdict(lambda:defaultdict(Counter))
            for r,(l,h) in enumerate(ex):
                for m,j in ex[r:]:
                    c,d=a+l+m,b+h+j
                    root=tuple(range(a))+tuple(range(c,c+b))
                    first=root+tuple(range(a,a+l))+tuple(range(c+b,c+b+h))
                    second=root+tuple(range(a+l,c))+tuple(range(c+b+h,c+d))
                    n=c+d
                    for col,U in A.columns(c,d):
                        for (g,u,v),num in Counter((restrict(n,z,root),restrict(n,z,first),restrict(n,z,second)) for z in U).items():
                            block[g][((l,u),(m,v))][col]+=Fraction(num,len(U))
            for g,table in block.items():
                keys=sorted({k for p in table for k in p})
                for (x,y) in table:
                    if x[0]==y[0]:
                        assert table[x,y]==table[y,x]
                yield (a,b,s,g),keys,table
def sdp(tag):
    from lp import setup,mv,report,log
    from scipy import sparse
    import clarabel as cb
    import numpy as np
    A,M,b,c,rules=setup(tag)
    cuts=[]
    cones=[cb.ZeroConeT(M.shape[0]),cb.NonnegativeConeT(A.n)]
    stats=[]
    for kind,keys,D in flags(A):
        n=len(keys)
        if n<=1:continue
        j,i=np.tril_indices(n)
        V=mv([D[keys[u],keys[v]] for u,v in zip(i,j)],A.n).tocsc()
        K=sparse.diags(np.where(i==j,1.,np.sqrt(2.)))@V
        cuts.append(-K);cones.append(cb.PSDTriangleConeT(n))
        stats.append((kind,n))
    log('blocks',stats)
    U=sparse.vstack([M,-sparse.eye(A.n)]+cuts,format='csc')
    d=np.r_[b,np.zeros(U.shape[0]-len(b))]
    s=cb.DefaultSettings()
    s.max_threads=2;s.verbose=True
    s.tol_gap_abs=s.tol_gap_rel=s.tol_feas=1.e-9
    sol=cb.DefaultSolver(sparse.csc_matrix((A.n,A.n)),-c,U,d,cones,s).solve()
    x=np.asarray(sol.x)
    log('ans',sol.status,-sol.obj_val,-sol.obj_val_dual)
    report(A,x,c)
    np.savez('psd'+tag+'.npz',x=x,z=sol.z)
if __name__=='__main__':sdp(sys.argv[1] if len(sys.argv)>1 else '4')
