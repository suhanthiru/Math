"""Exact qubit sectors of a separately invariant physical operator in all charts."""
from phys_modes5 import *
@cache
def rlabels(i):return {l:j for j,l in enumerate(labcache(i))}
@cache
def colors(i):
    w,c,p=info(i)
    out=[]
    for Z,T in planes(2,5,c).items():
        assert len(T)==1
        l,(B,f)=next(iter(T.items()))
        S=invariant((l,),0,'a'*p+'b'*(5-p))
        if not S.shape[1]:continue
        assert S.shape[1]==1
        q=(B*Mat(S.tolist()))
        v=np.array(primitive(q)[0].tolist(),dtype='i8').ravel()
        assert len(v)==len(model(2,5,c).w[Z])
        out.append((Z,v))
    return sorted(out, key=lambda a:-a[0][0])
def rowbound(X):
    if not X.shape[0]:return 0
    assert maxint(X.data)*X.shape[1]<2**62
    return maxint(np.asarray(abs(X).sum(axis=1)))
def color_tests(i,L,I,E,a):
    assert len(I)
    den=lcm(*map(int,a))
    assert maxint(E.data)*den<2**62
    D=E.copy()
    D.data*=den//a[E.indices]
    assert np.array_equal(D[I].toarray(),den*np.eye(len(I),dtype='i8'))
    for l,q in colors(i):
        j=rlabels(i)[L+(l,)]
        _,ids,P,Q,C,d=read_rel(i,j)
        if not len(Q):continue
        N=sp.hstack([-C,sp.diags(d,dtype='i8',format='csr')],format='csr')[:,np.argsort(np.r_[P,Q])]
        T=D[ids//len(q)]
        b=q[ids%len(q)]
        assert maxint(T.data)*maxint(b)*max(1,rowbound(N))<2**62
        T.data*=np.repeat(b,np.diff(T.indptr))
        H=(N@T).tocsr()
        H.sum_duplicates();H.eliminate_zeros()
        H=clean_cols(H.T).T.tocsr()
        if not H.nnz:continue
        yield l,H
@cache
def allcolors(i,L):
    I,E,a=selection(L+(i2(5,cc(i)),),i,True)
    if not len(I):return I,()
    return I,tuple(color_tests(i,L,I,E,a))
def count(i):
    t=perf_counter();rows=[]
    for L in chartsP(i):
        I,T=allcolors(i,L)
        for l,H in T:rows.append([l[0],len(I),H.shape[0],H.nnz,rowbound(H)])
    print(i,colors(i),'counts labels, equations, nnz, row sum',flush=True)
    for l,q in colors(i):
        U=np.array([r[1:] for r in rows if r[0]==l[0]])
        if len(U):print(l,len(U),'sum',U.sum(0),'max',U.max(0),flush=True)
    print('seconds',perf_counter()-t,flush=True)
if __name__=='__main__':
    for i in range(5):count(i)
