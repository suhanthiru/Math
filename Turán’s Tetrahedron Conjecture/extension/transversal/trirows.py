"""Local moment relaxation at a hypothetical minimum of the pair-cover ratio.
All floating point. The rows are deliberately expressed as unnormalized counts."""
from itertools import combinations,permutations,product
from math import factorial
from fractions import Fraction as Q
from functools import cache
def colex(n,k):return sorted(combinations(range(n),k),key=lambda t:t[::-1])
def data(n):
    P=colex(n,2);T=colex(n,3)
    ts=[tuple(P.index(u) for u in combinations(t,2)) for t in T]
    used=set()
    tags=[(tuple(P.index(tuple(sorted(p[i] for i in a))) for a in P),
           tuple(T.index(tuple(sorted(p[i] for i in a))) for a in T)) for p in permutations(range(n))]
    for g in product((0,1),repeat=len(P)):
        if not any(g):continue
        for h in product(*(range(1+int(any(g[u] for u in a))) for a in ts)):
            if n==4 and all(h):continue
            if g+h in used:continue
            L=tuple((tuple(g[i] for i in a),tuple(h[i] for i in b)) for a,b in tags)
            used.update(x+y for x,y in L)
            yield g+h,L
@cache
def basis(n):return tuple(data(n))
def tag(g,h,t):
    return (g[1+2*t]<<1)+(g[2+2*t]<<2)+h[t]
def valid():
    out=[]
    for n in (3,4):
        for a,L in basis(n):
            table={}
            def add(k,y=1):table[k]=table.get(k,0)+y
            for g,h in L:
                m=g[0];i=tag(g,h,0)
                cost=sum(g[:3])-h[0]
                if n==3:
                    add('h',cost)
                    add('U',m*g[1])
                    add('tri',m*g[1]*g[2]*h[0])
                    if m and i!=1:
                        add(('b',i))
                if n==4:
                    j=tag(g,h,1)
                    add('triunion',m*g[1]*g[2]*h[0]*(3*g[3]-g[3]*g[4]*g[5]))
                    add('e2',m*g[5])
                    add('dh',g[3]*cost)
                    add('r0',g[3]*g[2]*(1-g[0])*(1-g[1])*(1-h[0]))
                    add('star',g[0]*g[1]*g[3])
                    add('path',g[0]*g[1]*g[4])
                    add('neigh',g[0]*g[1]*g[3]*h[3])
                    if m and i!=1 and j!=1 or not m and i>=2 and j>=2:
                        add(('z',m,i,j))
            out.append((n,a,{k:Q(y,len(L)) for k,y in table.items() if y}))
    return out
def systems(c,p=Q(14,25),slo=Q(19,10),shi=None):
    # All inequalities give a nonnegative expectation, setting e²=1.
    T=valid()
    signs=(0,2,3,4,5,6,7)
    def matrix(h):
        D=h.get
        b=lambda i:D(('b',i),0)
        M=lambda m,i,j:D(('z',m,i,j),0)
        one=D('e2',0)
        col=[c*one-D('h',0),p*D('star',0)-D('neigh',0)]
        miss=(0,2,4,6)
        col.append(c*(one-D('star',0)+D('path',0))-2*sum(b(i) for i in miss))
        for i in signs:col.append(c*b(i)-2*sum(M(1,i,j) for j in miss))
        for i in signs:col.append(c*b(i)-2*sum(M(1,i,j) for j in signs))
        col.append(c*one-2*sum(b(i) for i in signs))
        col.append(c*b(0)-2*D('r0',0))
        col.append(c*D('U',0)-2*D('star',0))
        col.append((3*c/2-slo)*D('tri',0)-D('triunion',0))
        if shi is not None:
            col.append(shi*D('U',0)-one)
            col.append(D('h',0)-(3*slo-p*shi**3)*one)
        # Given an isolated singleton missing from a covered pair, charge
        # its d excess to its own star. Applicable to all t in (0,1].
        for r in (Q(1,3),Q(1,2),Q(2,3)):
            col.append(c*r*b(0)+(1-r)**2/(4*r)*D('star',0)-D('r0',0))
        g1=[[one]+[b(i) for i in signs]]
        g1+=[[b(i)]+[M(1,i,j) for j in signs] for i in signs]
        g0=[[M(0,i,j) for j in signs[1:]] for i in signs[1:]]
        return one,D('dh',0)-c*D('U',0),col,[g1,g0]
    return T,[matrix(h) for n,t,h in T]
def solve(c,p=Q(14,25),dump=False,slo=Q(19,10),shi=None):
    import numpy as np
    import clarabel as cb
    from scipy import sparse
    T,X=systems(c,p,slo,shi)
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
        np.savez('trisols.npz',x=sol.x,z=sol.z,c=float(c),p=float(p))
    print('relax',float(c)/3,float(slo),shi,sol.status,sol.obj_val,sol.obj_val_dual,flush=True)
    return sol
if __name__=='__main__':
    from pathlib import Path
    import sys
    sys.path.insert(0,str(Path('../../.deps').resolve()))
    print('bases',len(basis(3)),len(basis(4)))
    if len(sys.argv)>2:
        c=3*Q(sys.argv[1]);p=Q(279,500)
        for sl in map(Q,sys.argv[2:]):
            solve(c,p,False,sl,sl+Q(1,20) if sl<3*c/2 else None)
    elif sys.argv[1:]:
        solve(3*Q(sys.argv[1]),Q(sys.argv[2]) if len(sys.argv)>2 else Q(14,25),True)
    else:
        for b in [Q(s) for s in ('.56','.58','.60','.61','.62','.63','.64','2/3')]:solve(3*b)
