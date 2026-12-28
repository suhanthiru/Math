"""Exact three-site tests for the derivative determinant cone."""
from itertools import product,combinations,permutations,combinations_with_replacement
from functools import cache,reduce
from math import gcd,lcm,prod,comb
from pathlib import Path
import flint
import numpy as np
from time import perf_counter
import gzip,json,sys
Z=flint.fmpz_mat
Q=flint.fmpq_mat
P=list(permutations(range(4)))
K4=[(0,1,2,3),(1,0,3,2),(2,3,0,1),(3,2,1,0)]
CUT=[(0,1,2,3),(0,1,2,7),(0,1,6,7),(0,2,5,7),(0,3,5,6)]
def inv(p):return tuple(p.index(j) for j in range(len(p)))
def mul(p,q):return tuple(p[i] for i in q)
def trans(i,j):
    p=list(range(4));p[i],p[j]=p[j],p[i]
    return P.index(tuple(p))
def mat(X):return Z(X.tolist())
def arr(M):return np.array([[int(x) for x in row] for row in M.tolist()],object)
def primitive(M):
    y=arr(M)
    return y//np.array([gcd(*v) for v in y.T],object)
def null(A):
    V,k=A.nullspace()
    if not k:return Z(A.ncols(),0)
    return mat(primitive(Z([row[:k] for row in V.tolist()])))
def kron(X):return reduce(np.kron,X)
def permarr(n):
    I=np.eye(n**4,dtype=np.int64).reshape([n]*8)
    return np.array([I.transpose(inv(p)+(4,5,6,7)) for p in P])
@cache
def perm(n,u=K4[0]):
    order=u+tuple((j+4)%8 for j in u)
    return permarr(n).transpose((0,)+tuple(j+1 for j in order)).reshape(24,n**4,n**4)
@cache
def gram(d):
    V=perm(2).reshape(24,256)
    g=V@V.T
    return np.array([[d**(int(x).bit_length()-1) for x in row] for row in g],np.int64)
@cache
def dual(d):
    A=Q(mat(gram(d)));H=null(mat(gram(d)))
    if H.ncols():
        B=Q(H);T=B*(B.transpose()*B).inv()*B.transpose()
        R=(A+T).inv()-T
    else:R=A.inv()
    assert A*R*A==A and R*A*R==R and A*R==R*A and R.transpose()==R
    h=lcm(*(int(x.denominator) for x in R.entries()))
    return arr(Z(24,24,[int(h*x) for x in R.entries()]))
@cache
def orb():
    r=np.indices((24,)*3).reshape(3,-1).T
    maps=[]
    for h in K4:
        M=[mul(h,mul(p,h)) for p in P]
        for L in (M,list(map(inv,M))):
            maps.append(np.array([P.index(p) for p in L])[r])
    v=np.min([np.sort(b,axis=1)@np.array([24**2,24,1]) for b in maps],axis=0)
    labels,idx,n=np.unique(v,return_inverse=True,return_counts=True)
    return idx,n,np.argsort(idx),np.r_[0,np.cumsum(n)[:-1]]
def group_sum(T):
    _,_,order,j=orb()
    return np.add.reduceat(T.reshape(-1,24**3)[:,order],j,axis=1)
def average(t):
    ix,n,_,_=orb()
    h=lcm(*map(int,n))
    z=group_sum(t)[0]*(h//n)
    return z//gcd(*z)
def controls():
    # Haar pair in d=2^m with spin-flipped partners, common spectator overlap squared 1/2.
    e=np.array([0,1,1,0])
    b=np.all(e[np.array(P)]==e,axis=1).astype(np.int64)
    A=perm(2).reshape(24,-1)
    E=np.array([[0,1],[-1,0]],np.int64)
    U=kron([np.eye(4,dtype=np.int64),E,E])
    H=U@perm(2,CUT[2])@U.T
    M=A@H.reshape(24,-1).T
    S=2**(2-(np.array(P)[:,:2]>=2).sum(axis=1))
    L=dual(3)
    V=L@M;s=L@S
    Y=[]
    for m in (1,2,3):
        w=dual(2**m)@b
        c=sum(j*kron([V[:,i]]*m+[s]*(3-m)) for i,j in enumerate(w) if j)
        x=average(c)
        Y.append(x)
    X=np.stack(Y)
    norm=group_sum(kron([gram(3)[0]]*3))[0]
    tr=X@norm
    assert (tr>0).all()
    print('control traces',tr,flush=True)
    return X
@cache
def embeddings(c):
    # Weight subspaces annihilated by nearest-neighbour upper generators.
    words=list(product(range(3),repeat=4))
    d={}
    for i,w in enumerate(words):
        h=tuple(w[:4-c].count(t)-w[4-c:].count(t) for t in range(3))
        if h==tuple(sorted(h,reverse=True)):d.setdefault(h,[]).append(i)
    B=[]
    for h,col in d.items():
        M=np.zeros((162,len(col)),np.int64)
        for j,r in enumerate(col):
            w=words[r]
            for s,x in enumerate(w):
                z=int(s>=4-c);t=x-1+z
                if t in (0,1):
                    f=w[:s]+(t+z,)+w[s+1:]
                    M[81*t+words.index(f),j]+=1-2*z
        V=null(mat(M))
        if V.ncols():
            A=np.zeros((81,V.ncols()),np.int64)
            A[col]=arr(V).astype(np.int64)
            B.append(A)
    return B
@cache
def local(u):
    V=perm(3,u)
    L=[]
    for A in embeddings(sum(i>=4 for i in u)):
        W=A.T@V@A
        # Prove invariance directly.
        H=mat(A.T@A)
        R=mat(A)
        H1=Q(H).inv()
        M=np.vstack([A.T@X for X in V])
        for T,Y in zip(V,W):
            assert Q(mat(T@A))==Q(R)*H1*Q(mat(Y))
        L.append(W.transpose(1,2,0))
    assert sum(X.shape[0]**2 for X in L)==23
    assert mat(np.vstack([X.reshape(-1,24) for X in L])).rank()==23
    assert mat(V.reshape(24,-1)).rank()==23
    return L
def tests():
    M=perm(3)
    A=np.eye(81,dtype=np.int64)*2
    def F(i,j):return M[trans(i,j)]
    T=(A-F(0,2))@(A-F(1,3))
    R=(A-F(0,3))@(A-F(1,2))@M[P.index(K4[1])]
    def pt(X):return X.reshape((3,)*8).swapaxes(3,7).reshape(81,81)
    def pieces(X):
        return np.stack([Y.ravel()@M.reshape(24,-1).T for Y in (X,F(0,1)@X,pt(pt(F(0,3))@pt(X)))])
    def terms(X):
        a,b,c=pieces(X)
        return np.stack([kron([a]*3)]+[kron([q]*i+[a]*(3-i)) for q in (b,c) for i in range(1,4)])
    W=group_sum(terms(T)-terms(R))
    assert not W[3].any()
    A=gram(3)
    G=np.stack([kron([A[j] for j in q]) for q in combinations_with_replacement([i for i,p in enumerate(P) if p[0]==1],3)])
    return group_sum(G),W
def blocks():
    for u in CUT:
        L=local(u)
        for b in combinations_with_replacement(range(len(L)),3):
            yield u,b,[L[j] for j in b]
def rawblock(L):
    # coefficient matrix of the restriction in an invariant (non-orthonormal) subspace
    shape=[len(X) for X in L]
    s=prod(shape)
    ix,n,g,a=orb()
    r=np.indices((24,)*3).reshape(3,-1)[:,g]
    q=np.indices(tuple(shape)).reshape(3,-1)
    i=np.repeat(q,s,axis=1);j=np.tile(q,s)
    V=np.zeros((s*s,len(n)),np.int64)
    assert prod(int(abs(X).max()) for X in L)*len(g)<2**60
    for h in range(0,s*s,64):
        W=1
        for e,X in enumerate(L):W=W*X[i[e,h:h+64,None],j[e,h:h+64,None],r[e,None,:]]
        V[h:h+64]=np.add.reduceat(W,a,axis=1)
    return mat(V),s
def restrict(T,d,Z0):
    G=Z(d,d,(T*Z0).entries())
    assert G==G.transpose()
    K=null(G)
    if not K.ncols():return None
    a=K.transpose().tolist()
    R=Z([[r*s for r in x for s in y] for i,x in enumerate(a) for y in a[:i+1]])
    return R*T
def build():
    t=perf_counter()
    X=controls()
    A,W=tests()
    print('shape',X.shape,'eq',A.shape,'ranks',mat(A).rank(),mat(W).rank(),flush=True)
    assert not (X@A.T).any() and not (X@W.T).any()
    z=mat(X.sum(0)[:,None])
    Ys=[mat(A)]
    for i,(u,b,L) in enumerate(blocks()):
        T,d=rawblock(L)
        C=restrict(T,d,z)
        if C is not None:Ys.append(C)
        if i%10==0:print(i,'rows',sum(Y.nrows() for Y in Ys),'sec',perf_counter()-t,flush=True)
    B=Z([v for Y in Ys for v in Y.tolist()])
    print('rank of constraints',B.nrows(),B.ncols(),B.rank(),perf_counter()-t,flush=True)
    N=null(B)
    R=mat(W)*N
    print('directions',N.ncols(),'effect rank',R.rank(),flush=True)
    print('target relations',null(R.transpose()).transpose(),flush=True)
    T,s,k=R.rref()
    piv=[next(j for j in range(R.ncols()) if T[i,j]) for i in range(k)]
    V=Z([[row[i] for i in piv] for row in N.tolist()])
    print('selected',V.ncols(),'largest bits',max(int(x).bit_length() for x in V.entries()),flush=True)
    Path('det_direction.json.gz').write_bytes(gzip.compress(json.dumps(arr(V).tolist()).encode(),mtime=0))
if __name__=='__main__':
    assert __debug__
    build()
