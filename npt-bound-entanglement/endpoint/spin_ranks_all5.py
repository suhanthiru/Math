"""Full exact support rank enumeration and reusable coordinate relations."""
from rank_spin5 import *
def filename(i,j):return folder/('chart%d_%03d.npz'%(i,j))
def full(i,check=False,reuse=False,comparison=None):
    t=perf_counter();W=chartlabels(i);shape=[];tall=0
    order=sorted(range(len(W)),key=lambda j:-chartdim(W[j],i))
    missing=[]
    for h,j in enumerate(order):
        L=W[j]
        path=filename(i,j)
        if reuse and path.exists():
            with np.load(path) as f:
                assert np.array_equal(f['L'],np.array(sum(L,())))
                n,r,c,s=f['stat']
        else:
            z=perf_counter()
            ids=selection(L,i)
            n=len(ids)
            try:
                A=gather(L,i,ids) if n else sp.csr_matrix((0,0),dtype='i8')
                P,Q,C,d=modbasis(A)
            except Exception as exc:
                print('problem',i,j,L,type(exc),str(exc),flush=True)
                if check:raise
                missing.append((i,j));continue
            r=len(P)
            assert r+len(Q)==n
            if n==0:
                assert not A.nnz
            c=A.shape[1];s=A.nnz
            S=sp.csr_matrix(C)
            np.savez(path,L=np.array(sum(L,())),ids=ids,P=P,Q=Q,data=S.data,indices=S.indices,indptr=S.indptr,d=d,stat=[n,r,c,s])
            if h<5 or h%30==0 or perf_counter()-z>8:
                print('chart',i,h,'block',j,'shape',n,r,c,s,'pivots',S.nnz,'max',maxint(C),maxint(d),'seconds',round(perf_counter()-z,3),'total',round(perf_counter()-t,2),flush=True)
            del A,P,Q,C,d,S
        if comparison is not None:
            m,b=comparison[i].get(L,(0,0))
            if (n,r)!=(m,b):
                print('disagreement',i,j,L,'dimension',n,m,'rank',r,b,flush=True)
                missing.append(('mismatch',i,j))
        shape.append((n,r,c,s))
        tall+=int(n>0)
    v=np.array(shape,dtype='i8')
    print('total',i,tall,'data',v.sum(0),'max',v.max(0),'missing',missing,'seconds',perf_counter()-t,flush=True)
    return v,missing
def build_all(compare=False,reuse=False,check=False,order=(0,1,2,3,4)):
    S=[];problems=[];st=perf_counter()
    if compare:
        from rankref5 import ref
        R=ref()
    else:R=None
    for i in order:
        v,missing=full(i,check=check,reuse=reuse,comparison=R)
        problems.extend(missing)
        S.append(v.sum(0))
        planar.cache_clear()
        gc.collect()
    print('all',np.array(S),'problems',problems,'seconds',perf_counter()-st,flush=True)
    assert not problems
    return np.array(S)
if __name__=='__main__':build_all(True)
