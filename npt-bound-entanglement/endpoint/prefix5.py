"""Branching, adjacent transpositions, dense coefficient retrieval and frames."""
from gram_field5 import *
from scipy import sparse as sp
from scipy import linalg as la
from fractions import Fraction
from itertools import chain
from typing import NamedTuple

def opbound(A):
    # An upper bound on the two-norm up to rounding.
    if sp.issparse(A):
        q=abs(A)
        return sqrt(float(q.sum(0).max())*float(q.sum(1).max()))
    return sqrt(la.norm(A,1)*la.norm(A,np.inf))
def fn(A):return la.norm(A.data if sp.issparse(A) else A)
def width(A):
    assert sp.isspmatrix_csr(A)
    return int(max(np.diff(A.indptr)))
def raw_dim(L,r):
    return tuple(len(model(len(x),r).groups[x]) for x in L)
@cache
def all_labels(r):
    return tuple(u+(v,) for u in multisets(sorted(model(3,r).groups),4) for v in sorted(model(2,r).groups))
@cache
def irrep_trace(r,l,p):
    M=model(len(l),r).S[p][l]
    return sum(frac(M[i,i]) for i in range(M.nrows()))
@cache
def sym_rank(L,r):
    t=sum(prod(irrep_trace(r,l,p+(r-1,)) for l in L) for p in permutations(range(r-1)))/factorial(r-1)
    assert t.denominator==1 and t>=0
    return int(t)
def symframes(folder,r):
    with np.load(folder/('frame%d.npz'%r),allow_pickle=False) as z:
        seen={}
        for i,t in enumerate(z['labels']):
            L=parse(t)
            assert L not in seen
            X=mat(z,'k%d_'%i)
            assert X.shape==(prod(raw_dim(L,r)),sym_rank(L,r))
            seen[L]=X
        assert set(seen)=={L for L in all_labels(r) if sym_rank(L,r)>0}
    return seen
def sym(M):
    return .5*(M+M.T)
@cache
def axisop(m,n,Akey):
    x,r,k,kind=Akey
    F=model(len(x),r).fgen[k][x]
    if kind=='W' and len(x)==3:F=np.eye(len(F))-.5*F
    if kind=='FW' and len(x)==3:F=F-.5*np.eye(len(F))
    return sp.kron(sp.eye(m,format='csr'),sp.kron(csr_matrix(F),sp.eye(n,format='csr'),format='csr'),format='csr')
def move(T,L,r,k=None,kind='S'):
    # Simultaneous transposition on all sites, or W, F W, or qubit swap.
    if k is None:k=r-2
    D=raw_dim(L,r)
    X=T
    for i,x in enumerate(L):
        if (kind=='Q' and len(x)==3) or (kind=='FW' and len(x)==2):continue
        A=axisop(prod(D[:i]),prod(D[i+1:]),(x,r,k,kind))
        X=A@X
    return X
def reorder(T,L,r,i,reverse=False):
    if i in [0,1]:return T
    if i in [2,3]:return move(T,L,r)
    assert r==5 and i==4
    a,b=(2,3) if reverse else (3,2)
    return move(move(T,L,r,a),L,r,b)
def read_block(buf,r,L):
    A=model(3,r);B=model(2,r)
    ix,l=index_map(sizes(L,A))
    ids=local_index(L,A)
    assert len(l)==len(ids)
    d=isqrt(len(ix));m=len(B.groups[L[-1]])
    assert len(ix)==d*d
    X=buf[ids,B.ranges[L[-1]]]
    H=np.empty((d,m,d,m))
    for i in range(m):
        H[:,i,:,:]=X[ix,i*m:(i+1)*m].reshape(d,d,m)
    return H.reshape(d*m,d*m)
def raw_field(buf,r,i,frames=None,reverse=False):
    # Return ordinary operators, compressed if requested.
    out={};hi=[0]*4
    start=perf_counter()
    for L in (all_labels(r) if frames is None else frames):
        H=read_block(buf,r,L)
        if frames is not None:T=frames[L]
        else:T=sp.eye(len(H),format='csr')
        U=reorder(T,L,r,i,reverse)
        V=U.T.tocsr()
        Y=V@H
        Z=V@Y.T
        out[L]=sym(Z)/sqrt(dd(L))
        hi=list(map(max,hi,[len(H),width(V),opbound(V),fn(H)]))
        del H,Y,Z,V,U
    print('raw',r,i,'peaks',hi,'sec',round(perf_counter()-start,3),flush=True)
    return out
def write_blocks(file,X):
    R={'labels':np.array([sum(L,()) for L in X],dtype=np.int32)}
    for i,x in enumerate(X.values()):R['v%d'%i]=x
    np.savez(file,**R)
def load_blocks(file):
    with np.load(file,allow_pickle=False) as z:
        return {parse(t):z['v%d'%i] for i,t in enumerate(z['labels'])}
def cut(folder,r,i,src='v',ready=False,reverse=False):
    c=(0,1,1,2,2)[i]
    folder=Path(folder)
    s=src+str(i)
    if r==4:
        A=np.empty(shape(r),dtype=np.float64);B=np.empty_like(A)
        gram_field(folder/(s+'.npz'),r,c,A)
        if c:tr4(A,B,crossing(3,r,c),crossing(2,r,c))
        return raw_field(B if c else A,r,i)
    assert r==5 and c>0
    if not ready:one(folder/(s+'.npz'),r,c,folder.parent)
    buf=np.memmap(folder.parent/'polybuf2.flat',mode='r',shape=shape(r),dtype=np.float64)
    frames=symframes(folder,r)
    X=raw_field(buf,r,i,frames,reverse)
    write_blocks(folder/(s+'rot%d.npz'%int(reverse)),X)
    return X
if __name__=='__main__':
    folder=Path(sys.argv[1])
    for i in sys.argv[2:]:
        cut(folder,5,int(i))
