"""Link test for regular oriented tripartite supports. Small SDP discovery."""
from small import *
def subset(n,k):
    return tuple(combinations(range(n),k))
def pair(i,j):
    if i>j:i,j=j,i
    return j*(j-1)//2+i
def P(i,j):return 1<<pair(i,j)
def sets(n):
    # Enumerate D by arbitrary subsequences of signed layers.
    # The first layer sign is + up to reflection, its colour is 0
    # up to cyclic rotation. The last sign is immaterial.
    D={}
    for d in product((1,2),repeat=n-2):
        s=(1,)+d
        for rest in product(range(3),repeat=n-1):
            c=(0,)+rest
            table=[[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                table[i][j]=(c[j]-c[i])*s[i]%3
                table[j][i]=(-table[i][j])%3
            k=min(code(table,p) for p in perms(n))
            D[k]=graph(n,k)
    return D
def host(n):
    C=sets(n)
    D=[]
    for k,d in sorted(C.items()):
        protect=[sum(P(i,j) for i,j in combinations(t,2)) for t in motifs(n) if allowed(d,t)]
        aut=[p for p in perms(n) if code(d,p)==k]
        free=set(z for z in range(1<<(n*(n-1)//2)) if all(z&q!=q for q in protect))
        while free:
            z=next(iter(free))
            orb={sum(P(i,j) for i,j in pairs(n) if z&P(p[i],p[j])) for p in aut}
            free.difference_update(orb);D.append((k,min(orb)))
    log('census',n,len(C),len(D))
    return C,sorted(D)
def labels(n):
    # Precompute relabellings, for all sizes <=n.
    return {p:[[pair(p[i],p[j]) for i,j in pairs(s)] for s in range(n+1)] for p in perms(n)}
def compile_rows(n):
    C,H=host(n)
    k0=n-1
    sites=pairs(n)
    pn=perms(n)
    def arc(t,i,j):
        return t[:,pair(i,j)]%3 if i<j else -(t[:,pair(j,i)]%3)%3
    T=defaultdict(list)
    for i,(k,w) in enumerate(H):T[k].append((i,w))
    # Each relabelled pair is encoded d+3*L.
    tables=[]
    for k,L in T.items():
        x=np.array([w for _,w in L],dtype='i8')
        A=np.array([[C[k][p[i]][p[j]] for i,j in sites] for p in pn],dtype='i1')
        B=np.array([[pair(p[i],p[j]) for i,j in sites] for p in pn],dtype='i1')
        tables.append(((x[:,None,None]>>B[None,:,:]&1)*3+A[None,:,:]).astype('i1'))
    z=np.concatenate(tables).reshape((-1,len(sites)))
    occ=np.arange(len(H)*len(pn))//len(pn)
    def codes(slots):
        sel=[t for t,(i,j) in enumerate(sites) if i in slots and j in slots]
        return z[:,sel]@(6**np.arange(len(sel)))
    def ext(r,leaf):
        pts=r+leaf
        return z[:,[pair(pts[i],pts[j]) for i,j in pairs(len(pts)) if j>=len(r)]]@(6**np.arange(len(pts)*(len(pts)-1)//2-len(r)*(len(r)-1)//2))
    def rowmat(kk,data):
        _,u=np.unique(kk,return_inverse=True)
        return sparse.coo_matrix((data,(u,occ)),shape=(int(u.max())+1,len(H))).tocsr()
    def trimmed(m):
        m.eliminate_zeros();return m[np.diff(m.indptr)>0]
    # Exact regularity and class sizes for every one-vertex extension.
    # Quotient the unmarked k0-1 vertices before taking rows.
    root=(0,)+tuple(range(1,k0))
    shifts=[]
    for rest in permutations(root[1:]):
        p=(0,)+rest
        sub=z[:,[pair(p[i],p[j]) for i,j in pairs(k0)]].copy()
        for l,(i,j) in enumerate(pairs(k0)):
            if p[i]>p[j]:sub[:,l]=sub[:,l]//3*3+(-sub[:,l])%3
        token=sub@(6**np.arange(len(pairs(k0))))
        mn=np.minimum(mn,token) if shifts else token;shifts.append(1)
    deg=z[:,pair(0,k0)]%3
    eq=sparse.vstack([trimmed(rowmat(mn,3*(deg==j)-1)) for j in (0,1)],format='csc')
    log('eq',eq.shape,eq.nnz)
    blocks=[]
    for r in range(n-2,-1,-2):
        s=(n-r)//2
        R=tuple(range(r))
        a=R+tuple(range(r,r+s))
        b=R+tuple(range(r+s,n))
        # For root r quotient by all root permutations via one canonical
        # ordered root code. Extra leaves kept labelled.
        roots=codes(R)
        A=ext(R,a[r:]);B=ext(R,b[r:])
        for h in np.unique(roots):
            ids=np.flatnonzero(roots==h)
            keys=np.unique(A[ids])
            if len(keys)<2:continue
            if r>=2:
                digits=h//6**np.arange(len(pairs(r)))%6
                def permute(pp):
                    t=0
                    for i,j in reversed(pairs(r)):
                        g=digits[pair(pp[i],pp[j])]
                        t=6*t+(g if pp[i]<pp[j] else g//3*3+(-g)%3)
                    return t
                if any(permute(pp)<h for pp in perms(r)):continue
            d=len(keys)
            x=np.searchsorted(keys,A[ids]);y=np.searchsorted(keys,B[ids])
            assert np.all(y<d) and np.all(keys[y]==B[ids])
            keep=x<=y
            u=x[keep];v=y[keep]
            m=sparse.coo_matrix((np.where(u==v,1.,np.sqrt(2)),(u+v*(v+1)//2,occ[ids[keep]])),shape=(d*(d+1)//2,len(H))).tocsr()
            blocks.append((r,h,d,keys,m))
    log('blocks',[(r,int(h),d) for r,h,d,keys,m in blocks])
    c=np.array([s.bit_count() for k,s in H],float)/len(sites)
    return H,eq,blocks,c
def probe(n):
    import clarabel as cb
    H,E,blocks,c=compile_rows(n)
    M=len(H)
    U=sparse.vstack([np.ones((1,M)),E,-sparse.eye(M)]+[-m for r,h,d,keys,m in blocks],format='csc')
    rhs=np.zeros(U.shape[0]);rhs[0]=1
    cones=[cb.ZeroConeT(E.shape[0]+1),cb.NonnegativeConeT(M)]+[cb.PSDTriangleConeT(d) for r,h,d,keys,m in blocks]
    s=cb.DefaultSettings()
    s.max_threads=1
    s.tol_gap_abs=s.tol_gap_rel=s.tol_feas=1.e-9
    sol=cb.DefaultSolver(sparse.csc_matrix((M,M)),-c,U,rhs,cones,s).solve()
    log('answer',sol.status,-sol.obj_val,-sol.obj_val_dual)
    log('top',sorted([(round(v,7),u) for v,u in zip(sol.x,H)],reverse=True)[:14])
    np.savez('link'+str(n)+'.npz',x=sol.x,z=sol.z,hosts=H)
if __name__=='__main__':probe(int(sys.argv[1]))
