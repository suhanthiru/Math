"""Transpose a coefficient tensor symmetric in the four physical qutrits.
Store the value of one ordered coefficient per orbit. No polynomial
normalizations other than local Hilbert-Schmidt weights are implicit.
"""
from path_algebra5 import *
from itertools import combinations_with_replacement as multisets
from math import comb,factorial

def comps(R):
    # Use all exactly nonzero positions. Separate equal-size orthogonal blocks.
    mask=R!=0.
    rows=set(range(len(R)));L=[];other=set()
    while rows:
        a=min(rows)
        I=np.zeros(len(R),bool);I[a]=True
        while True:
            J=mask[I].any(0)
            Y=mask[:,J].any(1)
            if np.array_equal(I,Y):break
            I=Y
        assert I.sum()==J.sum()>0
        u,v=np.flatnonzero(I),np.flatnonzero(J)
        assert rows.issuperset(u) and not other.intersection(v)
        rows.difference_update(u);other.update(v)
        L.append((len(u),u,v,R[u][:,v]))
    return sorted(L,key=lambda a:a[0])
@cache
def choose(n):
    return np.array([[comb(j+i,i+1) for j in range(n)] for i in range(4)],dtype=np.int32)
def rank4(a,b,c,d,n,sorted_=False):
    if not sorted_:
        a,b=np.minimum(a,b),np.maximum(a,b)
        c,d=np.minimum(c,d),np.maximum(c,d)
        a,c=np.minimum(a,c),np.maximum(a,c)
        b,d=np.minimum(b,d),np.maximum(b,d)
        b,c=np.minimum(b,c),np.maximum(b,c)
    T=choose(n)
    return T[0,a]+T[1,b]+T[2,c]+T[3,d]
def groups(T):
    m=len(T)
    u=np.array(list(multisets(range(m),4)),dtype=np.int32)
    h=np.array([s for s,*_ in T],np.int32)
    key=h[u]@np.array([2**15,2**10,2**5,1],np.int32)
    ix=np.argsort(key)
    for I in np.split(ix,np.flatnonzero(np.diff(key[ix]))+1):
        yield tuple(map(int,h[u[I[0]]])),u[I]
def tr4(A,B,T,R,batch=3100000,verbose=False):
    # Apply T to each of four physical axes and R to the label.
    n=len(T);m=len(R)
    assert A.shape==B.shape==(comb(n+3,4),m) and A is not B
    C=comps(T)
    start=perf_counter()
    count=0;work=0
    # Compute in a canonical order that does not have to coincide with rank4.
    rows={};cols={};blocks={}
    for d in {s[0] for s in C}:
        for D,j in [(rows,1),(cols,2),(blocks,3)]:
            D[d]=np.array([s[j] if s[0]==d else np.zeros((d,d) if j==3 else d) for s in C],dtype=np.float64 if j==3 else np.int32)
    for step,(dim,group) in enumerate(groups(C)):
        h=max(1,batch//(m*prod(dim)))
        # row selection only removes duplicates inside groups of equal components.
        pos=[np.arange(d,dtype=np.int32).reshape(tuple(d if i==j else 1 for j in range(4))) for i,d in enumerate(dim)]
        asc=[pos[i]<=pos[i+1] for i in range(3)]
        for o in range(0,len(group),h):
            G=group[o:o+h]
            r=len(G)
            def inds(X):
                return rank4(*(X[d][G[:,i],:].reshape((r,)+pos[i].shape) for i,d in enumerate(dim)),n)
            H=A[inds(cols)].reshape(r,-1,m)
            work+=H.size
            # Transform the four slots, bringing each next axis to the front.
            for j,d in enumerate(dim):
                H=H.reshape(r,d,-1)
                H=blocks[d][G[:,j]]@H
                H=H.reshape(r,d,-1,m).transpose(0,2,1,3)
            H=H.reshape(r,*dim,m)@R.T
            ix=inds(rows)
            # Keep one representative in the chosen component and within-group order.
            if any(dim[i]==dim[i+1] and dim[i]>1 for i in range(3)):
                ok=np.ones(ix.shape,dtype=bool)
                for j in range(3):
                    if dim[j]!=dim[j+1] or dim[j]==1:continue
                    v=G[:,j]==G[:,j+1]
                    if np.any(v):ok[v]&=asc[j]
                B[ix[ok]]=H[ok]
                count+=int(ok.sum())
            else:
                B[ix]=H
                count+=ix.size
        if verbose and step%10==0:
            print('cross',step,dim,'work',work,'out',count,'sec',round(perf_counter()-start,2),flush=True)
    assert count==len(A)
    return work

def shape(r):
    n=model(3,r).n
    m=model(2,r).n
    return comb(n+3,4),m
def direct(A,T,R):
    n=len(T)
    D=np.arange(n,dtype=np.int32)
    x=A[rank4(D[:,None,None,None],D[None,:,None,None],D[None,None,:,None],D[None,None,None,:],n)]
    y=x@R.T
    for i in range(4):
        y=np.tensordot(y,T.T,axes=(0,0))
    y=np.moveaxis(y,0,-1)
    return y.reshape(n**4,-1)
def run():
    if not __debug__:raise RuntimeError('Enable assertions')
    rng=np.random.default_rng(9292)
    for r in [3,4]:
        for c in range(1,r//2+1):
            T=crossing(3,r,c);R=crossing(2,r,c)
            A=rng.normal(size=shape(r));B=np.full_like(A,np.nan);Z=B.copy()
            count=tr4(A,B,T,R)
            tr4(B,Z,T.T,R.T)
            n=len(T)
            W=rank4(*(np.indices((n,)*4,dtype=np.int32).reshape(4,-1)),n)
            err=np.max(abs(B[W]-direct(A,T,R)))
            print('r,c',r,c,'processed',count,'roundtrip',np.max(abs(Z-A)),'direct',err,flush=True)
            assert max(np.max(abs(Z-A)),err)<1.e-12
if __name__=='__main__':run()
