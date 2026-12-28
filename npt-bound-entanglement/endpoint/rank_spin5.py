"""A dimension certificate via modular echelon forms and exact left annihilators."""
from spin_raw5 import *
from math import isqrt
import gc
m61=2**61-1
@cache
def reconstruct(z,p):
    if not z:return (0,1)
    s=isqrt(p//2)
    u,v=p,z
    a,b=0,1
    while v>s:
        k,r=divmod(u,v)
        u,v=v,r
        a,b=b,a-b*k
    if b<0:v=-v;b=-b
    if b>s or not b or gcd(v,b)!=1:raise ValueError((z,p,'try more primes'))
    assert (v-b*z)%p==0
    return (v,b)
def sim(T,p):
    h=np.unique(T)
    R={int(v):reconstruct(int(v),p) for v in h}
    n,m=T.shape
    A=np.zeros((m,n),dtype='i8');d=np.ones(m,dtype='i8')
    for j in range(m):
        I=np.flatnonzero(T[:,j])
        row=[R[int(T[i,j])] for i in I]
        q=lcm(*(b for a,b in row))
        c=[a*(q//b) for a,b in row]
        assert max([q,*map(abs,c)])<2**62
        d[j]=q
        A[j,I]=c
    return A,d
def exact_check(A,P,Q,C,d):
    if len(P)*len(Q)==0:return
    assert maxint(A.data)*A.shape[0]<2**62
    bound=max(maxint(C),maxint(d))*maxint(np.asarray(abs(A).sum(axis=0)))
    X=sp.csr_matrix(C);Y=A[P];Z=A[Q]
    if bound>=2**62:
        # Sparse arbitrary integer dot products, only for large coefficient rows.
        for j in range(len(Q)):
            g=defaultdict(int)
            for a in range(X.indptr[j],X.indptr[j+1]):
                k=X.indices[a];h=int(X.data[a])
                for b in range(Y.indptr[k],Y.indptr[k+1]):
                    g[Y.indices[b]]+=h*int(Y.data[b])
            for a in range(Z.indptr[j],Z.indptr[j+1]):
                g[Z.indices[a]]-=int(d[j])*int(Z.data[a])
            assert not any(g.values())
    else:
        R=X@Y-sp.diags(d,format='csr',dtype='i8')@Z
        assert not R.nnz or maxint(R.data)==0
def modbasis(A,p=m61):
    # Transpose so every pivot indexes an independent row of A.
    n,m=A.shape
    if not n or not A.nnz:
        return np.zeros(0,'i4'),np.arange(n),np.zeros((n,0),'i8'),np.ones(n,'i8')
    M=nmod_mat((A.T.toarray()%p).tolist(),p)
    B,r=M.rref(inplace=True)
    if r==n:return np.arange(n),np.zeros(0,'i4'),np.zeros((0,n),'i8'),np.zeros(0,'i8')
    P=[];j=-1
    for i in range(r):
        j=next(k for k in range(j+1,n) if B[i,k])
        P.append(j)
    P=np.array(P,'i4')
    Q=np.setdiff1d(np.arange(n),P)
    if len(Q)*3<n:
        Z=np.array([[int(B[i,int(j)]) for j in Q] for i in range(r)],'i8')
    else:Z=np.array(B.tolist()[:r],dtype='i8')[:,Q]
    del B,M
    C,d=sim(Z,p)
    exact_check(A,P,Q,C,d)
    return P,Q,C,d
def block(A):
    t=perf_counter()
    P,Q,C,d=modbasis(A)
    print('exact rank',len(P),'of',A.shape,'free',len(Q),'max',maxint(C),maxint(d),'nonzero',np.count_nonzero(C),'seconds',perf_counter()-t,flush=True)
    return P,Q,C,d
def largest(i=4,j=1):
    L=sorted(chartlabels(i),key=lambda L:chartdim(L,i),reverse=True)[j]
    ids=selection(L,i)
    A=gather(L,i,ids)
    print('raw',i,j,L,A.shape,A.nnz,flush=True)
    return block(A)
if __name__=='__main__':largest()
