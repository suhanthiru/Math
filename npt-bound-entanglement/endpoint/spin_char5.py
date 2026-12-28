"""Exact dimensions after site symmetrization, using traces on support generators."""
from spin_ranks_all5 import *
def sitegroup(L):
    return [p+(4,) for p in permutations(range(4)) if tuple(L[j] for j in p)==L[:-1]]
@cache
def labcache(i):return chartlabels(i)
def read_rel(i,j):
    L=labcache(i)[j]
    with np.load(filename(i,j)) as z:
        assert np.array_equal(z['L'],np.array(sum(L,())))
        P=z['P'];Q=z['Q'];d=z['d']
        C=sp.csr_matrix((z['data'],z['indices'],z['indptr']),shape=(len(Q),len(P)))
        ids=z['ids']
    return L,ids,P,Q,C,d
def integral(x):
    assert x.denominator==1,x
    return int(x)
def trcoord(X,g):
    c=Counter()
    for a,b in zip(X,g):
        if a:c[int(b)]+=int(a)
    return integral(sum((F(t,z) for z,t in c.items()),F(0)))
def chars(i,j,detail=False):
    L,ids,P,Q,C,d=read_rel(i,j)
    if not len(ids):return {(0,1,2,3,4):(0,0)}
    D=dims(L,i)
    K,E,a=selection(L,i,True)
    assert np.array_equal(K,ids)
    T=np.arange(prod(D)).reshape(D)
    n=len(ids);r=len(P)
    G=sitegroup(L)
    Z={}
    for p in G:
        if p==(0,1,2,3,4):
            Z[p]=(n,r);continue
        g=T.transpose(p).ravel()[ids]
        H=E[g]
        # trace on a subspace equals the diagonal sum in the pivot coordinate system.
        h=trcoord(H.diagonal(),a)
        if not r:s=0
        else:
            X=H[P]
            b=X[:,P].diagonal()
            c=Counter()
            for v,z in zip(b,a[P]):
                if v:c[int(z)]+=int(v)
            if len(Q):
                Y=X[:,Q].T.tocsr()
                assert maxint(X.data)*maxint(C.data)<2**62
                s=Y.multiply(C).tocoo()
                for v,jj in zip(s.data,s.row):
                    if v:c[int(a[Q[jj]])*int(d[jj])]+=int(v)
            s=integral(sum((F(t,z) for z,t in c.items()),F(0)))
        Z[p]=(h,s)
    if detail:print('trace',i,j,Z,flush=True)
    return Z
def symdim(Z):
    A=B=H=0
    for p,(u,h) in Z.items():
        q=tuple(p[a] for a in p)
        v,k=Z[q]
        A+=u*u+v
        B+=(u-h)**2+v-k
        H+=h*h+k
    a,b,h=[integral(F(k,2*len(Z))) for k in [A,B,H]]
    assert 0<=h+b<=a
    return a,b,a-b,h
def check(i):
    t=perf_counter()
    T=[];dimsum=0
    for j,L in enumerate(chartlabels(i)):
        g=chars(i,j)
        a,b,h,u=symdim(g)
        T.append([a,b,h,u])
        dimsum+=g[(0,1,2,3,4)][1]*(24//len(sitegroup(L)))*prod(dim(l) for l in L)
    z=np.array(T).sum(0)
    print('chart',i,'full,complement,tangent,spin matrices',z,'physical spin rows',dimsum,'seconds',round(perf_counter()-t,2),flush=True)
    return z
def run(order=range(5)):
    return np.array([check(i) for i in order])
if __name__=='__main__':run()
