"""Exact three-replica test with two orthonormal pairs on four qutrits.
The only arithmetic dependencies are NumPy and python-flint. Input files
contain integer Gram factors. The objective is specified independently.
"""
from functools import cache,reduce
from itertools import permutations,product,combinations_with_replacement
from fractions import Fraction as F
from math import prod,lcm
from pathlib import Path
import numpy as np
import flint,sys,time

P=list(permutations(range(3)))
S=list(combinations_with_replacement(range(6),4))
words=list(product(range(4),repeat=3))
charge=lambda w:(sum(i//2 for i in w),sum(i%2 for i in w))
pairs=[(u,v) for u in words for v in words if charge(u)==charge(v)]
place={x:j for j,x in enumerate(pairs)}
position={x:j for j,x in enumerate(S)}
full=np.array([position[tuple(sorted(x))] for x in product(range(6),repeat=4)])
digits=list(product(range(3),repeat=3))
d={w:i for i,w in enumerate(digits)}
comp=lambda p,q:tuple(p[i] for i in q)
inverse=lambda p:tuple(p.index(i) for i in range(3))


def reduce_equal():
    # Distinct ket and bra color words, identical total phase counts.
    # Symmetry reduction acts on real parts of all expectations.
    labels=np.arange(1,len(pairs)*len(S)+1).reshape(len(pairs),len(S))
    def xy(w):return tuple(i^2 for i in w)
    def reorder(w,p):return tuple(w[i] for i in p)
    def change(fn):
        a=[P.index(fn(p)) for p in P]
        return [position[tuple(sorted(a[i] for i in s))] for s in S]
    links=[]
    for p in P:
        i=[place[reorder(u,p),v] for u,v in pairs]
        links.append((i,change(lambda a:comp(a,p))))
        j=[place[u,reorder(v,p)] for u,v in pairs]
        links.append((j,change(lambda a:comp(inverse(p),a))))
    links.extend([([place[v,u] for u,v in pairs],change(inverse)),
                  ([place[xy(u),xy(v)] for u,v in pairs],range(len(S)))])
    test=[i for i,s in enumerate(S) if all(P[p][2]==2 for p in s)]
    equal=[]
    for i,(u,v) in enumerate(pairs):
        if u[2]//2!=v[2]//2:continue
        if u[2]!=v[2]:
            labels[i,test]=0
        else:
            j=place[u[:2]+(0,),v[:2]+(0,)]
            equal.append((i,j))
    while True:
        old=labels.copy()
        for i,j in links:np.minimum(labels,labels[np.ix_(i,j)],out=labels)
        for i,j in equal:
            labels[i,test]=labels[j,test]=np.minimum(labels[i,test],labels[j,test])
        if np.array_equal(labels,old):break
    _,ix=np.unique(labels.ravel(),return_inverse=True)
    ix=ix.reshape(labels.shape)
    assert np.all((ix==0)==(labels==0)) and ix.max()==426
    return ix


def frames(c):
    e=np.eye(27,dtype=np.int64)
    if c==0:
        u,v,w=[e[d[x]] for x in [(1,0,0),(0,1,0),(0,0,1)]]
        z=sum((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))*e[d[p]] for p in P)
        return [e[0,None,:].T,z[:,None],np.column_stack((u-v,u+v-2*w))]
    u=sum(e[d[i,0,i]] for i in range(3))
    v=sum(e[d[0,i,i]] for i in range(3))
    return [e[d[0,0,1],:,None],(e[d[0,1,2]]-e[d[1,0,2]])[:,None],np.column_stack((u+v,u-v))]


@cache
def matrices(c):
    # m_p=Tr(V_p X), so X expands in the TRANSPOSED permutations.
    V=np.zeros((6,27,27),dtype=np.int64)
    for i,p in enumerate(P):
        for j,w in enumerate(digits):
            V[i,j,d[tuple(w[x] for x in p)]]=1
    G=V.reshape(6,-1)@V.reshape(6,-1).T
    A=np.array([[{27:7,9:-3,3:2}[a] for a in row] for row in G],dtype=np.int64)
    assert np.array_equal(G@A,120*np.eye(6,dtype=np.int64))
    U=V.transpose(0,2,1)
    if c:U=U.reshape(6,3,3,3,3,3,3).swapaxes(3,6).reshape(6,27,27)
    return [((J.T@U)@J).reshape(6,-1).T@A for J in frames(c)]


@cache
def coeffs(c,a):
    mats=[matrices(c)[i] for i in a]
    dims=[2 if i==2 else 1 for i in a]
    n=prod(dims)
    assert prod(max(abs(int(x)) for x in M.ravel()) for M in mats)*24<2**62
    V=reduce(np.kron,mats)
    V=V.reshape([q for h in dims for q in (h,h)]+[-1]).transpose(0,2,4,6,1,3,5,7,8).reshape(n*n,-1)
    B=np.zeros((len(S),n*n),dtype=np.int64)
    np.add.at(B,full,V.T)
    return flint.fmpz_mat(B.tolist()),n


@cache
def lists(c):
    # Sorted words in each sign class, selecting one side of party swap.
    w={}
    for u in words:
        a,b=u[:3-c],u[3-c:]
        if tuple(sorted(a))!=a:continue
        i,j=charge(a);l,m=charge(b)
        w.setdefault((i-l,j-m),[]).append(u)
    return [u for (i,j),u in w.items() if 2*i<=3-2*c]


def readblock(name,d):
    B=d[name]
    assert B.dtype.kind=='i' and B.ndim==2
    M=flint.fmpz_mat(B.tolist())
    return M*M.transpose()


def objective(H,num,den,labels):
    # Entries of a quadratic form H on the two matched dyads.
    out=[0]*(1+int(labels.max()))
    for i,j in product(range(2),repeat=2):
        u=(0,j,2+i);v=(0,i,2+j)
        for p in product((0,1),repeat=4):
            index=labels[place[u,v],position[tuple(sorted(p))]]
            out[index]+=H[i][j]*(-num)**sum(p)*den**(4-sum(p))
    return out


def verify(file,r):
    start=time.perf_counter()
    labels=reduce_equal()
    t=labels[place[(0,0,0),(0,0,0)],0]
    assert t
    with np.load(file,allow_pickle=False) as z:
        assert z['bits'].dtype.kind=='i' and z['bits'].shape==()
        bits=int(z['bits'])
        assert 0<bits<256
        den=(1<<(2*bits))*120**4
        gram=[0]*(1+int(labels.max()))
        blockcount=0
        for name in z.files:
            if name in ('bits','B2'):continue
            assert name.startswith('B') and len(name)==7
            c,h,*a=map(int,name[1:])
            assert c in (0,1) and all(v in (0,1,2) for v in a)
            rows=lists(c)[h]
            A=readblock(name,z)
            V,n=coeffs(c,tuple(a))
            assert A.nrows()==n*len(rows)
            for i,u in enumerate(rows):
                for j,v in enumerate(rows):
                    if j<i:continue
                    l=u[:3-c]+v[3-c:]
                    w=v[:3-c]+u[3-c:]
                    ix=labels[place[l,w]]
                    R=flint.fmpz_mat(n*n,1,[A[i*n+x,j*n+y] for x in range(n) for y in range(n)])
                    scale=1 if i==j else 2
                    for k,e in zip(ix,(V*R).entries()):gram[k]+=scale*int(e)
            blockcount+=1
        q=objective([[r.denominator**2,r.denominator*r.numerator],
                     [r.denominator*r.numerator,r.numerator**2]],1,2,labels)
        qden=16*r.denominator**2
        residual=[F(x,qden)-F(y,den) for x,y in zip(q,gram)]
        old='B2' in z.files
        if old:
            A=readblock('B2',z)
            assert A.nrows()==2
            term=objective([[int(A[i,j]) for j in (0,1)] for i in (0,1)],4979,10000,labels)
            residual=[v-F(w,(1<<(2*bits))*10000**4) for v,w in zip(residual,term)]
    center=residual[t]
    radius=sum(abs(v) for i,v in enumerate(residual) if i not in (0,t))
    lower=center-radius
    print(file,'blocks',blockcount,'old',old,'ratio',r,'center',float(center),'error',float(radius),
          'lower',float(lower),'seconds',round(time.perf_counter()-start,3),flush=True)
    print('exact',lower,flush=True)
    return lower


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    assert verify(Path(sys.argv[1]),F(sys.argv[2]))>0
