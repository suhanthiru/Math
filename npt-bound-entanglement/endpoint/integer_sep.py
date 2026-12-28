"""Exact two-site one-sided separability certificate.

Requires only numpy and python-flint. Run without -O.
See one-sided.md for the twirling argument.
"""
import numpy as np
import flint
from pathlib import Path
from itertools import permutations,combinations_with_replacement
from functools import cache
from math import prod
import hashlib,sys
from fractions import Fraction

Q_WEIGHT = 33
ALT_WEIGHT = 8

P=list(permutations(range(4)))
def inv(p):return tuple(p.index(i) for i in range(4))
def comp(p,q):return tuple(p[i] for i in q)
@cache
def permutations4(n):
    V=np.eye(n**4,dtype=np.int64).reshape([n]*8)
    return np.array([V.transpose(inv(p)+(4,5,6,7)) for p in P])
@cache
def gram(n):
    H=permutations4(n).reshape(24,-1)
    return H@H.T

@cache
def orbits():
    A=np.arange(24**3).reshape(24,24,24)
    L=[np.array([P.index(inv(p)) for p in P])]
    for t in [(1,0,2,3),(0,2,1,3)]:
        L.extend([np.array([P.index(comp(t,p)) for p in P]),
                  np.array([P.index(comp(p,t)) for p in P])])
    while True:
        H=A.copy()
        A=np.minimum(A,A.swapaxes(0,1))
        for g in L:A=np.minimum(A,A[np.ix_(g,g,g)])
        if np.array_equal(A,H):break
    a,u,v=np.unique(A.ravel(),return_inverse=True,return_counts=True)
    return u,len(a),int(max(v))

def fold(y):
    u,n,h=orbits()
    assert y.dtype==np.int64 and y.shape==(24,24,24)
    assert int(np.max(abs(y)))*h<2**62
    r=np.zeros(n,dtype=np.int64)
    np.add.at(r,u,y.ravel())
    return r
def row(a,b,c):
    return fold(np.einsum('i,j,k->ijk',a,b,c))
def equations():
    # Tr over both physical sites of the first input slot leaves I_2/2.
    G=gram(3);H=gram(2)
    j=P.index((3,1,2,0))
    target=row(2*G[0]-G[j],2*G[0]-G[j],H[j])
    # The alternating character on the first three slots evaluates
    # to 6 det(rho). The physical-site average gives 3 times their sum.
    alt=sum((-1)**sum(p[u]>p[v] for u in range(4) for v in range(u+1,4))*G[k]
            for k,p in enumerate(P) if p[-1]==3)
    target=Q_WEIGHT*target-ALT_WEIGHT*row(alt,G[0],H[0])
    E=[]
    for a,b in combinations_with_replacement(range(6),2):
        assert P[a][0]==P[b][0]==0
        for i,p in enumerate(P):
            if p[0]==0:continue
            q=list(p);q[p.index(0)]=p[0];q[0]=0
            E.append(row(G[a],G[b],2*H[i]-H[P.index(tuple(q))]))
    return target,np.stack(E)

@cache
def transposed(n,c):
    assert 0<=c<=3
    V=permutations4(n)
    for j in range(c):V=V.swapaxes(1+j,5+j)
    if n==2:return V.reshape(24,8,2,8,2)[:,:,0,:,0]
    return V.reshape(24,81,81)

def atom(X,Y,Z,W):
    # Input arrays with at most 81 rows. The simple bounds below
    # ensure exact evaluation on signed 64-bit integers.
    vals=[int(np.max(abs(T))) for T in (X,Y,Z)]
    a,b,c=[T.shape[1] for T in (X,Y,Z)]
    assert W.dtype==np.int64 and W.ndim==2 and W.shape[0]==a*b*c
    m=int(np.max(abs(W)))
    assert m<=10**6 and m*m*(a*b*c)**2*prod(max(1,v) for v in vals)*orbits()[2]*2<2**62
    L=W.reshape(a,b,c,-1)
    for i in range(W.shape[1]):
        for j in range(i+1):
            A=np.einsum('ijk,lmn->iljmkn',L[...,i],L[...,j]).reshape(a*a,b*b,c*c)
            for T in (X,Y,Z):
                A=np.tensordot(A,T.reshape(24,-1),axes=(0,1))
            yield fold(A)*(1 if i==j else 2)

def matrix(data):
    seq=[];dims=[]
    for i,c in enumerate(data['c']):
        c=int(c)
        ops=[]
        for key,n in [('R',3),('S',3),('T',2)]:
            H=data[key+str(i)]
            V=transposed(n,c)
            assert H.ndim==2 and H.dtype==np.int64 and H.shape[0]==len(V[0])
            assert np.max(abs(H.astype(object)))<=10
            ops.append(H.T@V@H)
        W=data['W'+str(i)]
        assert np.max(abs(W.astype(object)))<=10**6
        seq.extend(atom(*ops,W))
        dims.append(W.shape[1])
    return np.stack(seq),dims

def verify(path):
    print('sha256',hashlib.sha256(path.read_bytes()).hexdigest())
    data=dict(np.load(path,allow_pickle=False))
    c,E=equations()
    A,dims=matrix(data)
    den=int(str(data['den']))
    y=[int(t) for t in data['y']]
    assert len(y)==len(A) and den>0
    i=0
    for r in dims:
        H=np.empty((r,r),dtype=object)
        for j in range(r):
            for k in range(j+1):
                H[j,k]=H[k,j]=y[i]
                i+=1
        p=flint.fmpz_mat(H.tolist()).charpoly()
        assert all(p[k]*(-1)**(r-k)>0 for k in range(r+1))
    assert i==len(A)
    print('strictly positive blocks',len(dims),'entries',i,'max size',max(dims))
    e=[int(t) for t in data['e']]
    assert len(e)==len(E)
    residual=np.array(y,dtype=object)@A+np.array(e,dtype=object)@E-den*c.astype(object)
    print('iso equalities used',sum(t!=0 for t in e),'denominator bits',den.bit_length())
    print('orbits',len(c),'nonzero residuals',np.count_nonzero(residual))
    assert not np.any(residual)
    print('Delta = det rho_1 + det rho_2 for marginals of half the plane projector')
    # Each of the two local rows is 2I-F. Using a unit input a=vec(U-bar)/sqrt(2)
    # therefore tests 4 Omega. The isometric compression S is PT(2 Omega).
    # The unnormalized alternator tests 6 det(rho_i), averaged over i.
    c_omega = 2**2 * Q_WEIGHT
    c_S = c_omega // 2
    c_Delta = (6 // 2) * ALT_WEIGHT
    u = Fraction(c_Delta,c_omega)
    h = Fraction(c_Delta,c_S)
    assert u==Fraction(2,11) and h==Fraction(4,11)
    print('unit a: 33 x 4 =',c_omega,'times Omega versus 8 x 3 =',c_Delta,'times Delta I')
    print('isometry U: 33 x 2 =',c_S,'times compression S versus 8 x 3 =',c_Delta,'times Delta I after PT and reordering')
    print('verified separable remainders: Omega - (%s) Delta I and S - (%s) Delta I' % (u,h))
if __name__=='__main__':
    assert __debug__
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('separable2.npz'))
