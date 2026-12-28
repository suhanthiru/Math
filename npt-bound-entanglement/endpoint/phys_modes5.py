"""Small physical-only linear charts, with trace weights in rational path coordinates."""
from spin_char5 import *
from pathlib import Path
from itertools import combinations_with_replacement
from functools import cache
from flint import fmpz
phys=Path('work/phys')
def cc(i):return (0,1,1,2,2)[i]
def order(i):
    return [(0,1,2,3,4),(0,1,2,3,4),(0,1,2,4,3),(0,1,2,4,3),(0,1,4,2,3)][i]
def i2(r,c):return (r-c,-c)
def physical(i):return sorted(model(3,5,cc(i)).w)
@cache
def chartsP(i):
    return {m[:-1]:j for j,m in enumerate(labcache(i)) if m[-1]==i2(5,cc(i))}
def dx(L,i=0):return tuple(len(model(3,5,cc(i)).w[l]) for l in L)
@cache
def weightsD(d,r,c):
    A=model(d,r,c)
    Z=Mat(A.M)
    for i,(l,a,b) in enumerate(A.tags):
        f=fmpq(dim(l),A.w[l][b])
        for j in range(Z.ncols()):Z[i,j]*=f
    return Z
@cache
def localchange(i):
    A=model(3,5,0)
    Z=weightsD(3,5,0)
    if i==5:
        B=model(3,4,0)
        R=weightsD(3,4,0)
        keep=(0,1,2,4)
        H=Mat(R.nrows(),len(A.P))
        for j,p in enumerate(A.P):
            v=col(p,3)
            t=B.P.index(tuple(keep.index(v[h]) for h in keep))
            for h in range(R.nrows()):H[h,j]=R[h,t]*(3 if p[3]==3 else 1)
    else:
        B=model(3,5,cc(i))
        H=Mat(weightsD(3,5,cc(i)).nrows(),len(A.P))
        p=order(i)
        R=weightsD(3,5,cc(i))
        for j,q in enumerate(A.P):
            t=A.P.index(tuple(p.index(q[h]) for h in p))
            for h in range(R.nrows()):H[h,j]=R[h,t]
    S=H*Z.transpose()*(Z*Z.transpose()).inv()
    assert S*Z==H
    L=lcm(*(int(x.q) for x in S.entries()))
    W=np.array((S*L).tolist(),dtype='i8')
    return A,B,W,L
def int_mat(A):
    h=lcm(*(int(x.q) for x in A.entries()))
    return np.array((A*h).tolist(),dtype='i8'),h
def to_mat(A):
    if isinstance(A,sp.spmatrix):A=A.toarray()
    return Mat(A.tolist())
def trace_group(L):
    return [p[:4] for p in sitegroup(L+((5,0),))]
def frame(L):
    I,E,a=selection(L+((5,0),),0,True)
    den=lcm(*map(int,a))
    assert maxint(E.data)*den<2**62
    return I,E.toarray()*(den//a)[None,:],den
def rulers(L):
    # Rows selected in the physical zero chart. The induced stabilizer action.
    I,E,d=frame(L)
    g=np.arange(len(E)).reshape(dx(L))
    return I,E,d,[E[g.transpose(p).ravel()[I]] for p in trace_group(L)]
def unitary_check(L,H):
    I,E,d,G=rulers(L)
    U=to_mat(H)
    for g in G:
        x=to_mat(g)
        assert x*U*x.transpose()==U*(d*d)
def smallL(s=0):
    active=((3,2,0),(4,1,0))
    if not s:return list(combinations_with_replacement(active,4))
    return [l for l in combinations_with_replacement(((2,2,1),(3,1,1),*active),4) if sum(t[2]>0 for t in l)==1]
def show():
    for i in range(6):
        A,B,W,h=localchange(i)
        print('chart',i,'change',W.shape,'den',h,'nnz',np.count_nonzero(W),'max',maxint(W),'row',abs(W).sum(1).max(),flush=True)
if __name__=='__main__':show()
