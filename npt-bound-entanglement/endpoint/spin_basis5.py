"""Exact generators for spectator and spin supports. Integers in rational path coordinates."""
from plane_map5 import *
from itertools import combinations_with_replacement
from flint import nmod_mat
import scipy.sparse as sp
from pathlib import Path
from collections import Counter
prime=1000003
folder=Path('work/plane')
charts=['aaaab','aaaaB','aaabA','aaaBA','aabAA']
def pivot(T):
    m,n=T.shape
    if m*n==0:return np.array([],dtype=np.int32)
    X,d=nmod_mat((T%prime).tolist(),prime).rref()
    u=-1;I=[]
    for j in range(d):
        u=next(i for i in range(u+1,n) if X[j,i])
        I.append(u)
    return np.array(I,dtype='i4')
def maxint(A):
    return max(int(A.max(initial=0)),-int(A.min(initial=0)))
def colred(A):
    if A.size==0:return np.zeros(A.shape,'i8')
    if A.dtype!=object:
        g=np.gcd.reduce(A,axis=0)
        assert g.min()>0
        return A//g
    for v in A.T:
        h=gcd(*(int(x) for x in v))
        assert h>0
        for j,x in enumerate(v):v[j]=int(x)//h
    if maxint(A)<2**62:return A.astype('i8')
    return A
@cache
def allowed(word):
    return tuple(p for p in permutations(range(len(word))) if all(word[j]==word[p[j]] for j in range(len(word))))
@cache
def unit(L,c,word):
    d=len(L);r=len(word)
    A=model(d,r,c)
    V=[A.S[p][L] for p in allowed(word)]
    den=lcm(*(int(x.q) for v in V for x in v.entries()))
    Z=np.array([[[int(x*den) for x in row] for row in v.tolist()] for v in V],dtype='i8')
    return Z,den
def kronrows(A):
    Z=A[0]
    for H in A[1:]:
        Z=(Z[:,:,None]*H[:,None,:]).reshape(len(Z),-1)
    return Z
def project_columns(M,S):
    dims=tuple(T.shape[1] for T in M)
    C=np.array(np.unravel_index(S,dims)).T
    out=np.zeros((len(C),prod(dims)),dtype='i8')
    for h in range(len(M[0])):
        out+=kronrows([T[h].T[j] for j,T in zip(C.T,M)])
    return out.T
@cache
def invariant(L,c,word):
    if not L:return np.ones((1,1),'i8')
    V,d=zip(*(unit(l,c,word) for l in L))
    N=prod(v.shape[1] for v in V)
    bound=prod(maxint(v) for v in V)*len(V[0])*N
    assert bound<2**62
    tr=np.prod([v.trace(axis1=1,axis2=2) for v in V],axis=0)
    a,r=divmod(int(tr.sum()),prod(d)*len(tr));assert r==0 and 0<=a<=N
    if a==0:return np.zeros((N,0),'i8')
    if a==N:return np.eye(N,dtype='i8')
    # The choice of columns is heuristic. The character and modular checks prove their span.
    I=np.random.default_rng(3417).permutation(N)
    t=min(N,a*2+20)
    while True:
        Y=project_columns(V,I[:t])
        b=pivot(Y[I[:t]])
        if len(b)==a:break
        assert t<N and len(b)<a
        t=min(N,2*t)
    return colred(Y[:,b])
def factor_permute(Z,dims,order):
    return Z.reshape((*dims,-1)).transpose((*order,len(dims))).reshape(Z.shape)
def sym(L,c,word):
    order=tuple(sorted(range(len(L)),key=lambda i:L[i]))
    J=tuple(L[i] for i in order)
    T=invariant(J,c,word)
    if L==J:return T
    G=model(len(J[0]),len(word),c)
    return factor_permute(T,tuple(len(G.w[h]) for h in J),tuple(np.argsort(order)))
@cache
def gauge(L,p,qubit=False,r=5):
    A=model(2,r);h=swap(r,p-1)
    I=tuple(range(r))
    U=A.S[I][L]+A.S[h][L]*(1 if qubit else -1)
    if not any(U.entries()):return np.zeros((0,len(A.w[L])),'i8')
    T=primitive(U)[0]
    Z=np.array(T.tolist(),dtype='i8')
    idx=pivot(Z.T)
    assert len(idx)==U.rank()
    return Z[idx]
def contract(S,H):
    n=S.shape[1]
    if not n:return S
    if any(len(v)==0 for v in H):return S
    U=sp.csr_matrix(H[0])
    for h in H[1:]:U=sp.kron(U,sp.csr_matrix(h),format='csr')
    assert maxint(U.data)*int(np.diff(U.indptr).max())*maxint(S)<2**62
    R=U@S
    if not R.any():return S
    Z=ZMat(R.tolist())
    V,d=Z.nullspace()
    assert d+Z.rank()==n
    if not d:return np.zeros((len(S),0),'i8')
    X=colred(np.array(V.tolist(),dtype=object)[:,:d].copy())
    if X.dtype==object or maxint(S)*maxint(X)*n>=2**62:
        Y=ZMat(S.tolist())*ZMat(X.tolist())
        return colred(np.array(Y.tolist(),dtype=object))
    return colred(S@X)
@cache
def active(L,p):
    assert len(L)>=2 and p in (2,3,4,5)
    k=len(L)-1
    if k==1:p=5
    V=sym(L,0,'a'*p+'b'*(5-p))
    if p==5:return V
    R=tuple(gauge(l,p,i==k) for i,l in enumerate(L))
    return contract(V,R)
@cache
def spectator(L,i):
    w=charts[i];c=sum(t.isupper() for t in w)
    return sym(L,c,w)
def all_active():
    B=model(2,5);t=perf_counter()
    for p in [5,4,3,2]:
        for k in [1,2,3,4]:
            n=r=d=e=m=0
            for l in combinations_with_replacement(B.L,k):
                for h in B.L:
                    Y=active(l+(h,),p)
                    n+=1;d+=Y.size;r+=Y.shape[1];m=max(maxint(Y),m);e+=np.count_nonzero(Y)
                    assert Y.dtype=='i8',(l,h,p,Y.shape,maxint(Y))
            print('active',p,k,'blocks',n,'total cols',r,'size',d,'nnz',e,'max',m,'sec',round(perf_counter()-t,2),flush=True)
    print(invariant.cache_info(),active.cache_info(),flush=True)
if __name__=='__main__':all_active()
