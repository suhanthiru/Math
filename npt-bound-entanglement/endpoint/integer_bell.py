"""Integer four-replica algebra for the two-plane Bell-spectrum test.

No optimization code is imported. The data are arbitrary integer trial
multipliers. All certificate inequalities depend only on integer/rational
arithmetic, the local matrix definitions and the proof in bell-proof.md.
"""
from functools import cache
from itertools import product, permutations, combinations_with_replacement
from fractions import Fraction as F
from math import prod, lcm, isqrt
from pathlib import Path
import time
import numpy as np
import flint

PER=list(permutations(range(4)))
V3=list(permutations(range(3)))
GROUPS=[('aabb',),('aaab',),('aaaa',),('abbB','aabA'),('aabB','aaaA'),
        ('aaaB',),('bbBB','abAB','aaAA'),('abBB','aaAB'),('aaBB',)]
SPECT=[('aa',),('ab',),('aA','bB'),('aB',)]
ROOT=Path(__file__).resolve().parent
BASE=2**40
TSTART=time.perf_counter()


def log(*args):
    print('%.1f'%(time.perf_counter()-TSTART),*args,flush=True)


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def comp(p,q):
    return tuple(p[i] for i in q)


def rule(u,v):
    assert len(u)==len(v)==4
    ket=[]
    bra=[]
    for i in range(4):
        if u[i].isupper():
            assert v[i].isupper()
            ket.append((v[i].lower(),i+4))
            bra.append((u[i].lower(),i))
        else:
            assert v[i].islower()
            ket.append((u[i],i))
            bra.append((v[i],i+4))
    assert sorted(x for x,j in ket)==sorted(x for x,j in bra)
    f=sum(x=='a' for x,j in ket)
    if f<2:
        a=str.maketrans('aAbB','bBaA')
        return rule(u.translate(a),v.translate(a))
    return f,inverse(tuple(j for _,j in sorted(ket)+sorted(bra)))


@cache
def perm(n):
    X=np.eye(n**4,dtype=np.int64).reshape([n]*8)
    return np.array([X.transpose(inverse(p)+(4,5,6,7)) for p in PER])


@cache
def reorder(n,idx):
    return perm(n).transpose((0,)+tuple(i+1 for i in idx)).reshape(24,n**4,n**4)


def product_columns(L):
    r=L[0]
    for v in L[1:]:
        r=np.kron(r,v)
    return r


@cache
def gram(n):
    V=perm(n).reshape(24,-1)
    return V@V.T


@cache
def pseudoinverse(n):
    M=flint.fmpz_mat(gram(n).tolist())
    K,d=M.nullspace()
    A=flint.fmpq_mat(M)
    U=flint.fmpq_mat([[int(K[i,j]) for j in range(d)] for i in range(24)])
    P=U*(U.transpose()*U).inv()*U.transpose()
    T=(A+P).inv()-P
    assert A*T*A==A and T*A*T==T and T.transpose()==T and A*T==T*A
    F0=[[F(str(T[i,j])) for j in range(24)] for i in range(24)]
    D=lcm(*(x.denominator for row in F0 for x in row))
    return np.array([[int(D*x) for x in row] for row in F0],dtype=np.int64),D


@cache
def orbits(k,f):
    # Invariant coefficients can be averaged over permutations of
    # sites, independent equal-letter permutations on both sides,
    # inversion, and a simultaneous swap of letters for f=2.
    M=np.array([[PER.index(comp(p,q)) for q in PER] for p in PER])
    inv=np.array([PER.index(inverse(p)) for p in PER])
    gens=[inv]
    for i in range(3):
        if i+1==f:
            continue
        p=list(range(4))
        p[i],p[i+1]=p[i+1],p[i]
        j=PER.index(tuple(p))
        gens.extend([M[j],M[:,j]])
    if f==2:
        j=PER.index((2,3,0,1))
        gens.append(M[j,M[:,j]])
    A=np.arange(24**(k+1),dtype=np.int64).reshape([24]*(k+1))
    while True:
        B=A.copy()
        for i in range(k-1):
            A=np.minimum(A,A.swapaxes(i,i+1))
        for h in gens:
            A=np.minimum(A,A[np.ix_(*([h]*(k+1)))])
        if np.array_equal(A,B):
            break
    _,ix,n=np.unique(A.ravel(),return_inverse=True,return_counts=True)
    return ix.ravel(),n


def ints(a):
    assert isinstance(a,np.ndarray) and a.dtype==np.int64
    return a.astype(object)


def dotexact(M,X):
    # Compute with Python arbitrary precision integers for object
    # arrays. In a numerical test pass use ordinary floating point.
    if X.dtype!=object:
        return np.asarray(M,dtype=float)@X
    # Avoid product with zero entries. All inputs are native Python
    # integers after conversion from signed machine words.
    rows=[]
    for v in M:
        nz=np.flatnonzero(v)
        row=np.zeros(X.shape[1],dtype=object)
        for i in nz:
            a=int(v[i])
            if a==1:
                row+=X[i]
            elif a==-1:
                row-=X[i]
            else:
                row+=a*X[i]
        rows.append(row)
    return np.array(rows,dtype=object)


def transform(A,ops):
    for i,M in enumerate(ops):
        V=np.moveaxis(A,i,0)
        Y=dotexact(M,V.reshape(V.shape[0],-1))
        A=np.moveaxis(Y.reshape((len(M),)+V.shape[1:]),0,i)
    return A


def residual(k,f,C):
    ids,N=orbits(k,f)
    d=lcm(*map(int,N))
    # Put the same rational mean on every element of an orbit.
    A=np.zeros(len(N),dtype=object)
    np.add.at(A,ids,C.ravel())
    A=A*(d//N).astype(object)
    A=A[ids].reshape(C.shape)
    B=transform(A,[pseudoinverse(3)[0]]*k+[pseudoinverse(2)[0]])
    m=int(A.ravel()@B.ravel())
    assert m>=0
    den=(BASE**4)*d*d*(pseudoinverse(3)[1]**k)*pseudoinverse(2)[1]
    return F(m,den)


def trace_test(k):
    return product_columns([gram(3)[0]]*k+[gram(2)[0]]).reshape([24]*(k+1))


def eq_marginal(k,slot,tests):
    # tests[i] is the index of a three-replica permutation on the
    # three surviving letters, in their original order.
    kept=[i for i in range(4) if i!=slot]
    r=[]
    for j,t in enumerate(tests):
        p=list(range(4))
        for a,b in enumerate(V3[t]):
            p[kept[a]]=kept[b]
        r.append(gram(2 if j==k else 3)[PER.index(tuple(p))])
    return r


def marginal_keys(k):
    return list(product((2,3),combinations_with_replacement(range(6),k),range(6)))


def marginal_ops(k,j):
    f,x,q=marginal_keys(k)[j]
    y=x+(q,)
    return [(f,eq_marginal(k,3,y),1),(f+1,eq_marginal(k,0,y),-1)]


@cache
def physical(u,v,typ):
    # Integer physical trace tests on the pair ab, times a positive
    # projection on the two spectator slots. For a product test the
    # second operator is another copy of the Werner factor.
    f,idx=rule('ab'+u,'ab'+v)
    Y=reorder(3,idx).reshape(24,9,9,9,9)
    I=np.eye(9,dtype=np.int64)
    X=I.reshape(3,3,3,3).swapaxes(0,1).reshape(9,9)
    W=2*I-X
    if typ==2:
        Z=W
    elif u[-1].isupper():
        A=X.reshape(3,3,3,3).swapaxes(1,3).reshape(9,9)
        Z=A if typ==0 else 3*I-A
    else:
        Z=I+X if typ==0 else I-X
    return np.einsum('ij,ab,piajb->p',W,Z,Y)


@cache
def retained(u,v):
    f,idx=rule('ab'+u,'ab'+v)
    return reorder(2,idx).reshape(24,4,4,4,4)


def eq_normal(u,v):
    W=retained(u,v).reshape(24,2,2,4,2,2,4)
    A=np.einsum('pabicbj->pacij',W)
    B=np.einsum('pbaibcj->pacij',W)
    return np.stack([X for Z in (A,B) for X in (Z[:,0,1],Z[:,1,0],Z[:,0,0]-Z[:,1,1])]).transpose(0,2,3,1).reshape(-1,24)


@cache
def normal_keys(k):
    return [(u,v,j) for w in SPECT for i,u in enumerate(w) for v in w[i:] for j in range(k+1)]+[('ab','ab',-1)]


def phy_list(k,u,v,j):
    if j<0:
        return [physical(u,v,2)]*k
    return [physical(u,v,0)]*j+[physical(u,v,1)]*(k-j)


def normal_ops(k,j,r):
    u,v,h=normal_keys(k)[j]
    f,_=rule('ab'+u,'ab'+v)
    return f,phy_list(k,u,v,h)+[eq_normal(u,v)[r]]


@cache
def smallmap(u,v,both):
    # Twice the triplet compression U (N-3*s*I) U^T with integer U.
    U=np.array([[1,0,0,0],[0,1,1,0],[0,0,0,1]],dtype=np.int64)
    d=np.diag([1,2,1]).astype(np.int64)
    z=np.array([0,1,-1,0],dtype=np.int64)
    C=2*np.einsum('ia,jb->ijab',U,U)-3*np.einsum('ij,a,b->ijab',d,z,z)
    if both:
        assert u==v=='ab'
        return np.einsum('ijab,klcd,pacbd->ikjlp',C,C,retained(u,v),optimize=True).reshape(9,9,24)
    return np.einsum('ijab,pacbd->icjdp',C,retained(u,v),optimize=True).reshape(12,12,24)


def add_small(C,k,idx,Z):
    if idx==len(SPECT)*(k+1):
        words=('ab',)
        m=-1
        d=9
    else:
        a,m=divmod(idx,k+1)
        words=SPECT[a]
        d=12
    assert Z.shape==(d*len(words),)*2
    for i,u in enumerate(words):
        for j,v in enumerate(words):
            f,_=rule('ab'+u,'ab'+v)
            P=phy_list(k,u,v,m)
            L=smallmap(u,v,m<0).reshape(-1,24)
            R=Z[d*i:d*i+d,d*j:d*j+d].ravel()@L
            insert(C[f],P+[R],1)


def insert(A,ops,w):
    # All the tensor products with integers use objects from the
    # outset. A large scalar w may exceed the machine-integer range.
    if not w:
        return
    V=[np.asarray(t,dtype=A.dtype) for t in ops]
    B=V[0]
    for x in V[1:]:
        B=B[...,None]*x
    A+=w*B


def readbases(data):
    R={}
    for n in (2,3):
        for c in range(3):
            L=[]
            total=0
            while 'J_%d_%d_%d'%(n,c,len(L)) in data:
                W=data['J_%d_%d_%d'%(n,c,len(L))]
                assert W.dtype==np.int64 and W.ndim==2 and W.shape[0]==n**4
                assert np.all(W>=-1) and np.all(W<=1)
                a=W.shape[1]
                L.append((W,slice(total,total+a*a)))
                total+=a*a
            assert total=={2:14,3:23}[n]
            R[n,c]=L
    return R


def gramkey(i,x):
    return 'G_'+'_'.join(map(str,(i,)+tuple(x)))


def grammap(R,n,c,idx):
    M=reorder(n,idx)
    return np.hstack([((J.T@M)@J).reshape(24,-1) for J,_ in R[n,c]])


def square(A):
    if A.dtype==object:
        # Multiplication is exact on the signed integers.
        assert all(type(x)==int for x in A.ravel())
        V=flint.fmpz_mat(A.tolist())
        return np.array((V*V.transpose()).tolist(),dtype=object).astype(object)
    return A@A.T


def gram_test(C,k,data,R,g,numerical=False):
    words=GROUPS[g]
    c=sum(x.isupper() for x in words[0])
    axes=[R[3,c]]*k+[R[2,c]]
    dtype=float if numerical else object
    G={}
    zc=0
    for idx in product(combinations_with_replacement(range(len(R[3,c])),k),range(len(R[2,c]))):
        atom=idx[0]+(idx[1],)
        key=gramkey(g,atom)
        if key not in data:
            continue
        M=data[key]
        B=M.astype(float)/BASE if numerical else ints(M)
        assert B.ndim==2 and B.shape[1]>=1
        Z=square(B)
        if not numerical:
            # The entries returned by FLINT are fmpz. Convert to
            # unbounded Python integers before the tensor operations.
            Z=np.array([int(x) for x in Z.ravel()],dtype=object).reshape(Z.shape)
        dims=[r[i][0].shape[1] for r,i in zip(axes,atom)]
        sl=tuple(r[i][1] for r,i in zip(axes,atom))
        d=prod(dims)
        w=len(words)
        assert Z.shape==(d*w,d*w)
        G[sl[0].start,atom]=(Z,sl,d,dims)
        zc+=B.shape[1]
    # Only the upper triangle of row labels is needed. The expectation
    # is real after conjugation averaging. The other triangle doubles it.
    h=k+1
    reorder_axes=tuple(i for j in range(h) for i in (j,j+h))
    for i,u in enumerate(words):
        for j,v in enumerate(words):
            if j<i:
                continue
            T=np.zeros([23]*k+[14],dtype=dtype)
            for Z,sl,d,dims in G.values():
                Y=Z[i*d:i*d+d,j*d:j*d+d]
                T[sl]=Y.reshape(dims*2).transpose(reorder_axes).reshape([a*a for a in dims])
            f,idx=rule(u,v)
            A=grammap(R,3,c,idx)
            B=grammap(R,2,c,idx)
            C[f]+=(1 if i==j else 2)*transform(T,[A]*k+[B])
    return len(G),zc


def newc(k,numerical=False):
    return {i:np.zeros([24]*(k+1),dtype=float if numerical else object) for i in (2,3,4)}


def weights(data,name,numerical):
    a=data[name]
    assert a.dtype.kind=='U'
    values=np.array([int(x) for x in a.ravel()],dtype=object).reshape(a.shape)
    return (values.astype(float)/BASE**2) if numerical else values


def equations(C,k,data,numerical=False):
    U=weights(data,'marg',numerical)
    keys=marginal_keys(k)
    assert U.shape==(len(keys),)
    for f in (2,3):
        G=np.zeros([6]*(k+1),dtype=U.dtype)
        for r,(i,x,q) in enumerate(keys):
            if f==i:
                G[x+(q,)]+=U[r]
        for off,slot,sgn in [(0,3,1),(1,0,-1)]:
            Z=[eq_marginal(k,slot,[j]*(k+1)) for j in range(6)]
            ops=[np.array([x[t] for x in Z]).T for t in range(k+1)]
            C[f+off]+=sgn*transform(G,ops)
    U=weights(data,'norm',numerical)
    keys=normal_keys(k)
    assert U.shape==(len(keys),96)
    for i,(u,v,j) in enumerate(keys):
        f,_=rule('ab'+u,'ab'+v)
        z=U[i]@eq_normal(u,v)
        if any(z):
            insert(C[f],phy_list(k,u,v,j)+[z],1)


def small(C,k,data,numerical=False):
    count=0
    for j in range(len(SPECT)*(k+1)+1):
        label='L_%d'%j
        if label not in data:
            continue
        X=data[label]
        T=X.astype(float)/BASE if numerical else ints(X)
        assert T.ndim==2 and T.shape[1]>=1
        Z=square(T)
        if not numerical:
            Z=np.array([int(x) for x in Z.ravel()],dtype=object).reshape(Z.shape)
        add_small(C,k,j,Z)
        count+=1
    return count


def verify(path):
    import hashlib,json
    H=hashlib.sha256(path.read_bytes()).hexdigest()
    data=dict(np.load(path,allow_pickle=False))
    k=int(data['k'])
    assert k in (2,3)
    log('k',k,'sha256',H)
    R=readbases(data)
    C=newc(k)
    C[3]+=BASE**2*trace_test(k).astype(object)
    nf=small(C,k,data)
    equations(C,k,data)
    log('positive triplet tests',nf,'with equalities')
    stats=[]
    for g in range(len(GROUPS)):
        b,r=gram_test(C,k,data,R,g)
        stats.append((b,r))
        log('gram group',g,'blocks',b,'columns',r)
    errs={}
    margins={}
    s=0
    t=10**12
    for f in (2,3,4):
        assert all(type(x)==int for x in C[f].ravel())
        v=residual(k,f,C[f])
        errs[f]=str(v)
        m=isqrt(v.numerator*t*t//v.denominator)+1
        s+=m
        margins[f]=str(F(m,t))
        log('family',f,'Frobenius error below',m,'/',t)
    # Use the elementary unit Frobenius bound for a density matrix.
    assert s<t
    out=dict(k=k,sha256=H,ordinary=stats,extra=nf,squared_error=errs,
             rational_upper=margins,total_F_upper=str(F(s,t)),
             bound_squared=str(F(s*s,t*t)))
    log('verified',s,t,'squared bound',out['bound_squared'])
    return out


if __name__=='__main__':
    import sys,json
    base=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'bell3.npz'
    result=verify(base)
    if '--record' in sys.argv[2:]:
        base.with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')

