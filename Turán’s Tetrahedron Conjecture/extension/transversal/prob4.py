"""Numerical exploration of the bounded S part of the shadow problem."""
from trirows import *
def columns4(x,y,p=Q(279,500)):
    # x <= sqrt(e) <= y
    T=list(basis(4))+[((0,)*10,(((0,)*6,(0,)*4),))]
    signs=list(range(8))
    def f(val):
        fid,L=val
        val={}
        for g,h in L:
            def a(t,z=1):val[t]=val.get(t,0)+z
            i=tag(g,h,0);j=tag(g,h,1);m=g[0]
            a('one');a('e',m);a('e2',m*g[5])
            a('star',m*g[1]*g[3]);a('path',m*g[1]*g[4]);a('U',m*g[1]);a('H',h[0])
            a('tri',m*g[1]*g[2]*h[0])
            a('triunion',m*g[1]*g[2]*h[0]*(3*g[3]-g[3]*g[4]*g[5]))
            a('cost',sum(g[:3])-h[0]);a('dcost',g[3]*(sum(g[:3])-h[0]))
            a('neigh',m*g[1]*g[3]*h[3])
            a(('b',m,i));a(('z',m,i,j))
            a('hess',m*(1-h[0]));a('sec',m*(g[1]-g[2])*(g[3]-g[4]))
        def d(t):return Q(val.get(t,0),len(L))
        u=d('U');e=d('e');s=d('one');e2=d('e2')
        st=d('star');v=d('path')
        b=lambda i:d(('b',1,i))
        M=lambda g,i,j:d(('z',g,i,j))
        A=[p*s-d('H'),p*st-d('neigh'), e-x*x*s,y*y*s-e,e2-x*x*e,y*y*e-e2,
           (3*y-s)*d('tri')-d('triunion'),
           y*e-d('hess')-x*d('sec')/2,
           y*(2*y*e-d('cost'))+d('dcost')-2*y*u]
        for i in signs:
            A.append(y*b(i)-sum(M(1,i,j) for j in signs if j!=1))
        # vertex localizers cost <= 2*y*d
        K=[[[M(g,i,j) for j in signs if g or j!=1] for i in signs if g or i!=1] for g in [0,1]]
        K.extend([[[e,u],[u,st]],[[y*s-e,y*e-u],[y*e-u,y*u-st]],[[s,e],[e,u]]])
        return s,d('cost')-2*y*e,A+[2*y*u-d('dcost')],K
    return [(4,k,None) for k,_ in T],[f(t) for t in T]
def solve(c,p,dump=False):
    import numpy as np
    import clarabel as cb
    from scipy import sparse
    T,X=columns4(c,p)
    e,d,A,K=zip(*X)
    n=len(X)
    e=np.array(e,float);d=np.array(d,float)
    cols=[e[None,:],-np.eye(n),-np.array(A,float).T]
    cones=[cb.ZeroConeT(1),cb.NonnegativeConeT(n),cb.NonnegativeConeT(len(A[0]))]
    for z in zip(*K):
        H=np.array(z,float);r=H.shape[1]
        j,i=np.tril_indices(r)
        cols.append(-(H[:,i,j]*np.where(i==j,1.,np.sqrt(2.))).T)
        cones.append(cb.PSDTriangleConeT(r))
    B=sparse.csc_matrix(np.vstack(cols))
    u=np.zeros(B.shape[0]);u[0]=1
    opts=cb.DefaultSettings()
    opts.max_threads=1;opts.verbose=False
    opts.tol_gap_abs=opts.tol_gap_rel=opts.tol_feas=2.e-10
    sol=cb.DefaultSolver(sparse.csc_matrix((n,n)),d,B,u,cones,opts).solve()
    if dump:
        for (k,t,h),v in zip(T,sol.x):
            if v>1.e-6:print(k,''.join(map(str,t)),round(v,7))
        print('prices',sol.z[0],sol.z[1+n:1+n+len(A[0])])
        np.savez('sprobs.npz',x=sol.x,z=sol.z,c=float(c),p=float(p))
    print('relax',float(c),float(p),sol.status,sol.obj_val,sol.obj_val_dual,flush=True)
    return sol

if __name__=='__main__':
    from pathlib import Path
    import sys
    sys.path.insert(0,str(Path('../../.deps').resolve()))
    for a in (sys.argv[1:] or ('1/3','.35','.38','.4','.42','.44','.46','.48','.50','.52','.54','.56')):
        solve(Q(a),Q(a)+Q(1,200),len(sys.argv)==2)
