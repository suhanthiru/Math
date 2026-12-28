"""Build exact spanning columns for chart spin supports in rational path coordinates."""
from basis_tidy5 import *
from functools import lru_cache
def info(i):
    w=charts[i];return w,sum(j.isupper() for j in w),[4,5,3,4,2][i]
def dims(L,i):
    c=info(i)[1]
    return tuple(len(model(len(h),5,c).w[h]) for h in L)
def chartlabels(i):
    w,c,p=info(i)
    A=model(3,5,c);B=model(2,5,c)
    return [l+(h,) for l in combinations_with_replacement(sorted(A.L),4) for h in sorted(B.L)]
def chartdim(L,i):
    w,c,p=info(i)
    V,d=zip(*(unit(l,c,w) for l in L))
    tr=np.prod([v.trace(axis1=1,axis2=2) for v in V],axis=0)
    a,r=divmod(int(tr.sum()),prod(d)*len(tr))
    assert r==0 and a>=0
    return a
@cache
def tiny(L,i):
    w,c,p=info(i)
    V,den=unit(L,c,w)
    Q=np.any(V!=0,axis=0)
    d,x=connected_components(sp.csr_matrix(Q),directed=False)
    out=[]
    for h in range(d):
        k=np.flatnonzero(x==h)
        T=np.ascontiguousarray(V[:,k][:,:,k])
        g=gcd(den,int(np.gcd.reduce(T.ravel())))
        out.append((k,((den//g),len(k),(T//g).tobytes())))
    return out
@cache
def sect(idx):
    V=[np.frombuffer(u,dtype='i8').reshape(-1,m,m) for d,m,u in idx]
    n=prod(x.shape[1] for x in V);z=prod(d for d,m,u in idx)*len(V[0])
    assert n<=243 and prod(maxint(v) for v in V)*len(V[0])*n<2**61
    M=project_columns(V,np.arange(n))
    a,r=divmod(int(M.trace()),z)
    assert r==0 and 0<=a<=n
    if a==0:return np.zeros(0,'i4'),np.zeros((n,0),'i8'),np.zeros(0,'i8')
    if a==n:return np.arange(n),np.eye(n,dtype='i8'),np.ones(n,'i8')
    # Select a coordinate set over a prime and check the exact extension over Q.
    I=pivot(M)
    assert len(I)==a
    W=Mat(M[:,I].tolist())*Mat(M[np.ix_(I,I)].tolist()).inv()
    R=colred(np.array(primitive(W)[0].tolist(),dtype='i8'))
    g=np.diag(R[I])
    assert (g>0).all() and np.array_equal(R[I],np.diag(g))
    return I,R,g
def selection(L,i,extend=False):
    D=dims(L,i)
    keys=[tiny(l,i) for l in L]
    I=[];v=[];a=[];b=[];coef=[];d=0
    for group in product(*keys):
        h,j=zip(*group)
        G,raw,q=sect(j)
        if not len(G):continue
        f=np.zeros(1,dtype='i4')
        for n,k in zip(D,h):f=(n*f[:,None]+k).ravel().astype('i4')
        I.append(f[G])
        if extend:
            r,u=np.nonzero(raw)
            a.append(f[r]);b.append(u+d);v.append(raw[r,u]);coef.append(q)
        d+=len(q)
    assert d==chartdim(L,i)
    ids=np.concatenate(I) if I else np.zeros(0,dtype='i4')
    if not extend:return ids
    if d==0:return ids,sp.csr_matrix((prod(D),0),dtype='i8'),np.ones(0,'i8')
    E=sp.csr_matrix((np.concatenate(v),(np.concatenate(a),np.concatenate(b))),shape=(prod(D),d))
    return ids,E,np.concatenate(coef)
def clean_cols(M):
    A=M.tocsc()
    A.sum_duplicates();A.eliminate_zeros()
    if not A.nnz:return sp.csr_matrix((A.shape[0],0),dtype='i8')
    C=A[:,np.flatnonzero(np.diff(A.indptr))]
    G=np.gcd.reduceat(C.data,C.indptr[:-1])
    C.data//=np.repeat(G,np.diff(C.indptr))
    return C.tocsr()
def productmat(A):
    Z=sp.csr_matrix(A[0])
    for M in A[1:]:Z=sp.kron(Z,sp.csr_matrix(M),format='csr')
    return Z
@lru_cache(maxsize=128)
def reference(L,p):
    return sp.csr_matrix(np.load(tag(L,p)))
def planar_blocks(L,i):
    w,c,p=info(i)
    K=[planes(len(l),5,c)[l] for l in L]
    for X in product(*K):
        ord=tuple(sorted(range(len(L)-1),key=lambda j:X[j][1]))+(len(L)-1,)
        J=tuple(X[j] for j in ord)
        V=reference(J,p)
        if not V.shape[1]:continue
        G=model(2,5)
        M=tuple(len(G.w[l]) for l in J)
        if X!=J:
            H=np.arange(prod(M)).reshape(M).transpose(tuple(np.argsort(ord))).ravel()
            V=V[H]
        U=[np.array(b[t][0].tolist(),dtype='i8') for b,t in zip(K,X)]
        A=productmat(U)
        assert maxint(V.data)*prod(int(abs(Z).sum(1).max()) for Z in U)<2**62
        B=clean_cols(A@V)
        if B.shape[1]:yield B
@lru_cache(maxsize=128)
def planar(L,i):
    B=list(planar_blocks(L,i))
    if not B:return sp.csr_matrix((prod(dims(L,i)),0),dtype='i8')
    return sp.hstack(B,format='csr')
@cache
def idle(L,i):
    return sp.csr_matrix(tidy(spectator(L,i)))
def columns(L,i,ids=None):
    D=dims(L,i)
    a=np.arange(prod(D)) if ids is None else ids
    z=np.array(np.unravel_index(a,D))
    for k in range(1,5):
        for I in combinations(range(4),k):
            H=I+(4,)
            K=tuple(j for j in range(4) if j not in I)
            U=planar(tuple(L[j] for j in H),i)
            if not U.nnz:continue
            V=idle(tuple(L[j] for j in K),i)
            if not V.nnz:continue
            h=np.ravel_multi_index(z[list(H)],tuple(D[j] for j in H))
            if K:l=np.ravel_multi_index(z[list(K)],tuple(D[j] for j in K))
            else:l=np.zeros(len(h),'i4')
            assert maxint(V.data)*maxint(U.data)<2**62
            if V.shape==(1,1):B=U[h]
            else:B=sp.kron(U,V,format='csr')[h*V.shape[0]+l]
            if B.nnz:yield B
def gather(L,i,ids=None):
    BX=list(columns(L,i,ids))
    if not BX:return sp.csr_matrix((prod(dims(L,i)) if ids is None else len(ids),0),dtype='i8')
    return clean_cols(sp.hstack(BX,format='csr'))
def stress(i=4,j=0,check=True,exact=False):
    t=perf_counter()
    L=sorted(chartlabels(i),key=lambda L:chartdim(L,i),reverse=True)[j]
    I,D,f=selection(L,i,True)
    print('selected',i,j,L,D.shape,D.nnz,'max',maxint(D.data),f.max(),'time',perf_counter()-t,flush=True)
    A=gather(L,i,I)
    print('generated',A.shape,A.nnz,'max',maxint(A.data),'time',perf_counter()-t,flush=True)
    if check:
        # Separate trial of raw reconstruction in a small finite field.
        H=gather(L,i)
        # Gathered columns have had their own gcd divided out. Use the same source for both sides.
        G=H.copy();G.data%=prime
        X=D@(sp.diags([pow(int(x),-1,prime) for x in f],dtype='i8',format='csr')@G[I])
        Y=X-G
        assert not np.any(Y.data%prime)
        print('extension passed',H.shape,H.nnz,perf_counter()-t,flush=True)
    U=sp.csr_matrix(A!=0)
    d,g=connected_components(U@U.T,directed=False)
    print('connect',d,Counter(g).most_common(4),flush=True)
    n=nmod_mat((A.toarray()%prime).tolist(),prime).rank()
    print('mod',n,'time',perf_counter()-t,flush=True)
    if exact:
        Y=ZMat(A.toarray().tolist())
        r=Y.rank()
        print('exact',r,'time',perf_counter()-t,flush=True)
        assert r==n
if __name__=='__main__':stress()
