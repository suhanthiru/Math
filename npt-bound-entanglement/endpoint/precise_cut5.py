"""A second certificate variant. Improved deterministic bounds for large cuts.

The verification of the original archive does not import this module.
"""
from verify_lift5 import *
from math import ceil
def neariso(U):
    # Only an upper bound on the largest singular value is needed.
    A=U.T.tocsr()
    V=A@U-sp.eye(U.shape[1],format='csr')
    d=fro(V)+3*(width(A)+2)*u*fro(U)**2
    assert d<1.e-4
    return d
def gram_strict(file,r,c,buf):
    A=model(3,r,c);B=model(2,r,c)
    n2=0.;e2=0.;d=0.;peak=[0]*4
    buf.fill(0)
    start=perf_counter()
    with np.load(file,allow_pickle=False) as z:
        seen=set()
        for i,t in enumerate(z['labels']):
            L=parse(t)
            assert L[:-1]==tuple(sorted(L[:-1])) and L not in seen
            seen.add(L)
            a='k%d_'%i
            V=mat(z,a)
            assert max(V.shape)<50000 and abs(V.data).max(initial=0)<1.e6
            H,pow2,rank,m=kernels(z,a,V.shape[1])
            d=max(d,neariso(V))
            h=fro(H)
            w=width(V);b=beta(V)
            assert b<200 and m<5000
            peak=list(map(max,peak,[w,b,m,rank]))
            o=orbit_size(L)
            n2+=o*one_block(V,H,L,A,B,buf)
            e2+=o*(((2*(w+1)*b+27)*h+(14+max(m,1).bit_length())*pow2)**2)
            del H,V
    print('strict Gram',file,'norm',sqrt(n2),'orthogonality error',d,'peaks',peak,'cost',sqrt(e2),'sec',round(perf_counter()-start,3),flush=True)
    return 1.0001*sqrt(n2)+1.e-60,1.1*u*sqrt(e2)+1.e-55
def wcost(T):
    R=csr_matrix(T)
    w=max(width(R),width(R.T.tocsr()))
    return (w+2)*beta(R)+w
def strict_field(folder,r,i):
    c=(0,1,1,2,2)[i]
    A=np.empty(shape(r))
    n,e=gram_strict(folder/('v%d.npz'%i),r,c,A)
    T=crossing(3,r,c);Q=crossing(2,r,c)
    assert max(x[0] for x in comps(T))<=13 and len(Q)<=42
    B=np.full_like(A,np.nan)
    tr4(A,B,T,Q)
    del A
    for start in range(0,len(B),200000):assert np.all(np.isfinite(B[start:start+200000]))
    # Absolute entry error <=u with exact zero pattern. Zero products
    # induce no rounding. Restoring the repeated entries costs sqrt(24).
    k=5.1*(4*wcost(T)+wcost(Q))
    print('strict crossed',i,'cost',k,'HS err',e,'+',k*u*n,flush=True)
    return B,e+k*u*n+1.e-55
def broken_dot(X,Y,limit=64):
    # X in CSC. All blocks meet disjoint slices of the inner index.
    m=X.shape[1]
    if m<=limit:return X.tocsr()@Y
    h=m//2
    out=broken_dot(X[:,:h],Y[:h],limit)
    out+=broken_dot(X[:,h:],Y[h:],limit)
    return out
def balanced_comp(T,H):
    X=T.a.T.tocsc()
    n=X.shape[1]
    m=width(X.tocsr())
    h=fro(H.a)
    if m<=96:
        Z=X.tocsr()
        Y=Z@H.a
        C=Z@Y.T
        w=m
    else:
        Y=broken_dot(X,H.a)
        C=broken_dot(X,np.ascontiguousarray(Y.T))
        w=64+(n-1).bit_length()
    x=1.01*(w+2)*u*beta(T.a)
    e=1.001*((2*T.n+T.e+x)*(T.e+x)*h+T.n*T.n*H.e)
    return Ball(C,e+1.e-70).sym()
def strict_cut(folder,i,frames):
    r=5;t=perf_counter()
    A,e=strict_field(folder,r,i)
    V={}
    for L,J in frames.items():
        X=Ball(read_block(A,r,L),e/sqrt(orbit_size(L))*1.001)
        T=J
        if i in (2,3,4):T=T.op(L,r)
        if i==4:T=T.op(L,r,r-3)
        V[L]=balanced_comp(T,X).scale(1./sqrt(dd(L)))
        del X
    print('strict cut',i,'max error',max(x.e for x in V.values()),'secs',round(perf_counter()-t,2),flush=True)
    return V
def two_signs(folder,frames):
    U=[cutbound(folder,4,i,'U') for i in (1,3)]
    A={L:U[0][L]+U[1][L] for L in U[0]}
    # C_b X_5 is on four untransposed equal slots after tracing b.
    return {L:nested(L,5,T,A,T) for L,T in frames.items()}
def signature(folder,fr):
    # Direct supplied changes in the gauge and two ordered Euler tests.
    z=np.load(folder/'offset.npz',allow_pickle=False)
    R={}
    for a,r in [('g',4),('h',4),('F5',5)]:
        M={};c=defaultdict(float)
        for i,t in enumerate(z[a+'labels']):
            L=parse(t);X=z[a+str(i)]
            assert L not in M and L[:-1]==tuple(sorted(L[:-1]))
            D=general_shape(L,r,a[0]=='F')
            assert X.shape==(prod(D),)*2 and X.dtype==np.float64
            n=fro(X)
            M[L]=stabilizer(X,L,D)
            c[L[:-1]]+=n
        if a=='F5':M=qremove(M,5)
        R[a]={L:Ball(H,400*u*c[L[:-1]]+1.e-70) for L,H in M.items()}
    return R
def with_change(folder,E,fr):
    D=signature(folder,fr)
    for a,b in [('g','g'),('h','h'),('F5','J5')]:
        for L,H in D[a].items():
            K=H.scale(1./E['b'])
            E[b][L]=E[b].get(L,0)+K
