"""Exact four-site one-identity-sector check. Python, numpy, python-flint.

No numerical linear algebra or optimization is used. A polynomial of degree
four records the physical permutation indices modulo site permutations.
All values, apart from bounded index maps and local matrices, are arbitrary
precision integers. Run without -O.
"""
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
from math import comb, factorial, prod
from functools import cache
from pathlib import Path
import numpy as np
import flint
import sys,hashlib
import integer_bell as ib
from integer_tn import coefficients,posmat
from integer_bell import log,PER

WORDS=('aaab','aaaB','aabA','aaAB')
SINGLE=(54,-27,18,-9,4)
STRONG=(864,-432,252,-126,59,-9)
Z=flint.fmpz
M=flint.fmpz_mat

@cache
def monomials(n,d):
    return list(combinations_with_replacement(range(n),d))

@cache
def fac(n,d):
    return np.array([prod(factorial(a) for a in Counter(w).values()) for w in monomials(n,d)],dtype=object)

@cache
def extend(n,d):
    # I[i,u] is the row of x_i x^u in the degree-d list.
    T={w:j for j,w in enumerate(monomials(n,d))}
    return np.array([[T[tuple(sorted((i,)+w))] for w in monomials(n,d-1)] for i in range(n)],dtype=np.int32)

@cache
def orbit_map():
    # The three a slots on either side, global transpose, and
    # permutation of the four sites. There is no swap of letters.
    X=np.array(monomials(24,4),dtype=np.int32)
    p=24**np.arange(4,-1,-1,dtype=np.int32)
    key=(X@p[:4])[:,None]+np.arange(24)
    S=[q for q in PER if q[3]==3]
    for g,h,inv in product(S,S,[False,True]):
        image=[ib.comp(g,ib.comp(ib.inverse(q) if inv else q,h)) for q in PER]
        H=np.array([PER.index(q) for q in image],dtype=np.int32)
        v=(np.sort(H[X],axis=1)@p[:4])[:,None]+H
        key=np.minimum(key,v)
    ids=np.unique(key,return_inverse=True)[1].reshape(len(X),24)
    assert ids.max()+1==6892
    return ids

def substitute(T,A,batch=2):
    """Apply x_i = sum_j A[j,i] y_j to T, returning 24 times the result.

    At a node labelled by a sorted list of differentiated output variables,
    store the derivatives in those directions and in every sorted list of
    the remaining input variables. Multilinearity gives the next matrix
    multiplication. A repeated variable contributes the factorial of its
    multiplicity to a full derivative.
    """
    n=T.shape[1]
    assert A.dtype==np.int64 and A.shape[0]==24
    k=A.shape[1]
    assert T.dtype==object and T.shape[0]==len(monomials(k,4))
    R=np.empty((len(monomials(24,4)),n),dtype=object)
    B=[M(A[i:].tolist()) for i in range(24)]
    def tree(X,d,lo):
        m=X.shape[1]
        I=extend(k,d)
        s=I.shape[1]*m
        L=M(k,s,X[I].ravel().tolist())
        W=B[lo]*L
        del L
        t=np.array(W.entries(),dtype=object).reshape(24-lo,-1,m)
        del W
        if d==1:
            yield t.reshape(-1,m)
        else:
            for j,Q in enumerate(t,lo):
                yield from tree(Q,d-1,j)
    for a in range(0,n,batch):
        U=T[:,a:a+batch]*fac(k,4)[:,None]
        i=0
        for Y in tree(U,4,0):
            R[i:i+len(Y),a:a+batch]=Y
            i+=len(Y)
        assert i==len(R)
    R*=((24//fac(24,4))[:,None])
    return R

def emit(out,T,A,B,batch=2):
    ids=orbit_map()
    assert B.dtype==np.int64 and B.shape==(24,T.shape[1])
    V=substitute(T,A,batch)
    Q=M(B.T.tolist())
    for l in range(0,len(V),128):
        X=V[l:l+128]
        Y=M(X.tolist())*Q
        np.add.at(out,ids[l:l+len(X)].ravel(),Y.entries())

def goal(out,den,a):
    # A swap on the qubit and on i physical sites evaluates S_i / binom(4,i)
    # after symmetrization. Eqs. use 2 rho_Q = I to remove an a slot.
    A=ib.gram(3)
    B=ib.gram(2)
    j=PER.index((3,1,2,0))
    W=np.zeros((5,1),dtype=object)
    for i,r in enumerate(a[:5]):W[i,0]=Z(-int(r)*comb(4,i)*den)
    emit(out,W,A[[0,j]].T,B[[j]].T)
    if len(a)==6:
        # Unnormalized alternator on the first three a slots at one site.
        V=sum((-1)**sum(p[u]>p[v] for u in range(4) for v in range(u+1,4))*A[i]
              for i,p in enumerate(PER) if p[3]==3)
        W[:]=0
        W[1,0]=Z(-int(a[5])*den)
        emit(out,W,np.stack([A[0],V],axis=1),B[[0]].T)

def eqs(out,tags,z):
    A=ib.gram(3)
    B=ib.gram(2)
    assert len(tags)==len(z)
    V={x:i for i,x in enumerate(monomials(6,4))}
    W=np.zeros((len(V),24),dtype=object)
    for tag,c in zip(tags,z):
        *x,i,j=map(int,tag)
        assert tuple(x) in V and all(PER[h][0]==0 for h in x)
        assert 0<=i<24 and 0<=j<24 and PER[i][0]!=0
        q=list(PER[i])
        q[q.index(0)]=q[0];q[0]=0
        assert PER[j]==tuple(q)
        t=V[tuple(x)]
        W[t,i]+=Z(2*c)
        W[t,j]-=Z(c)
    emit(out,W,A[:6].T,B.T)

@cache
def sort_rows(k):
    I=np.zeros([k]*4,dtype=np.int32)
    x=np.array(monomials(k,4),dtype=np.int32)
    for p in permutations(range(4)):
        I[tuple(x[:,p].T)]=np.arange(len(x))
    return I

def tabulate(T,axes,atom,W,P):
    assert len(atom)==len(axes)==5
    assert all(0<=a<len(r) for a,r in zip(atom,axes))
    dims=[r[a][0].shape[1] for r,a in zip(axes,atom)]
    sl=[r[a][1] for r,a in zip(axes,atom)]
    assert W.shape[0]==prod(dims)
    # Remove zero rows only to save time. The integer map J W is
    # unrestricted, so every block gives a positive test.
    I=np.flatnonzero(np.any(W,axis=1))
    if len(I)==0:return
    U=M(W[I].tolist())
    Y=U*P*U.transpose()
    j=np.array(np.unravel_index(I,dims),dtype=np.int32)
    ids=[(p[:,None]*d+p)+s.start for p,d,s in zip(j,dims,sl)]
    h=sort_rows(23)[tuple(ids[:4])]
    np.add.at(T,(h.ravel(),ids[4].ravel()),Y.entries())

def groups(data,z,den):
    L=[[] for _ in WORDS]
    l=0
    for i,row in enumerate(data['labels']):
        g,*atom=map(int,row)
        assert 0<=g<len(WORDS)
        W=data['W%d'%i]
        assert W.dtype==np.int64 and W.ndim==2
        r=W.shape[1]
        assert r>0
        n=r*(r+1)//2
        P=posmat(z[l:l+n],r,den)
        L[g].append((atom,W,P))
        l+=n
    log('positive blocks',sum(map(len,L)),'entries',l)
    return L,l

def positive(out,data,L,batch):
    R=ib.readbases(data)
    for g,word in enumerate(WORDS):
        c=sum(x.isupper() for x in word)
        axes=[R[3,c]]*4+[R[2,c]]
        T=np.zeros((len(monomials(23,4)),14),dtype=object)
        for atom,W,P in L[g]:tabulate(T,axes,atom,W,P)
        f,idx=ib.rule(word,word)
        assert f==3
        A=ib.grammap(R,3,c,idx)
        B=ib.grammap(R,2,c,idx)
        log('group',g,'word',word,'atoms',len(L[g]),'nonzero monomials',np.count_nonzero(T))
        emit(out,T,A,B,batch)
        log('completed group',g)

def verify(path,batch=2,expected=SINGLE):
    assert __debug__
    log('file',path,'sha256',hashlib.sha256(path.read_bytes()).hexdigest())
    data=dict(np.load(path,allow_pickle=False))
    z,den,u,v=coefficients(data)
    assert u==v==1 and data['a'].dtype==np.int64 and tuple(data['a'])==expected
    log('denominator bits',den.bit_length(),'target',expected)
    L,l=groups(data,z,den)
    out=np.zeros(6892,dtype=object)
    goal(out,den,expected)
    log('target transformed')
    eqs(out,data['eq'],z[l:])
    log('equalities',len(z)-l)
    positive(out,data,L,batch)
    log('orbits',len(out),'nonzero residuals',np.count_nonzero(out))
    assert not np.any(out)
    log('verified coefficients of S_0 through S_4',expected[:5])
    if len(expected)==6:log('coefficient of the site-averaged unnormalized alternator',expected[5])
if __name__=='__main__':
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('single_strong.npz'),expected=STRONG)
