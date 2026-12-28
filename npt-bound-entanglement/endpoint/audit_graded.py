"""Independent direct pure-state contractions for a sparse complex example."""
import numpy as np
from itertools import permutations,product,combinations
from math import comb
from rungs import Rungs,mat,flint
def inputs(n):
    rng=np.random.default_rng(5758)
    out=[]
    for _ in range(2):
        A=np.zeros((3**n,2),complex)
        u=rng.choice(3**n,6,replace=False)
        for i,w in enumerate(([1,1+1j,1],[1+1j,2,1j])):
            A[u[3*i:3*i+3],i]=np.array(w)*rng.choice([1j,-1j,1,-1],3)
        assert np.array_equal(A.conj().T@A,np.diag([4,7]))
        out.append(A)
    return out
def raw_moments(A,B,n):
    T=[x.reshape((3,)*n+(2,)) for x in (A,B)]
    P=np.array(list(permutations(range(3))))
    places=np.arange(n+1)
    words=np.array(list(product(range(6),repeat=n+1)))
    out={}
    for f in (0,1,2,3):
        V=[T[0]]*f+[T[1]]*(3-f)
        U=[np.stack(np.nonzero(v),axis=1) for v in V]
        entries=np.array(list(product(*U))).transpose(0,2,1)
        coeff=np.prod([v[tuple(entries[:,:,j].T)] for j,v in enumerate(V)],axis=0)
        vals=[]
        # At each site permute the three ket indices, look up bra amplitudes directly.
        for w in np.array_split(words, max(1,len(words)//144)):
            R=np.ones((len(entries),len(w)),complex)
            for j,v in enumerate(V):
                Y=entries[:,places,P[w,j]]
                R*=v[tuple(Y.transpose(2,0,1))]
            a=np.sum(coeff[:,None]*R.conj(),axis=0)
            assert np.array_equal(a,a.round())
            vals.extend(a.real.astype(np.int64))
        out[f]=np.asarray(vals).reshape((6,)*(n+1))
    x=[]
    for f in (2,3):
        T=out[f]
        # Flip the a,b names while keeping the slot positions.
        S=out[3-f]
        rev=np.array([next(i for i,h in enumerate(P) if tuple(h)==tuple(2-p[::-1])) for p in P])
        S=S[np.ix_(*([rev]*(n+1)))]
        x.append(sum((S+T).transpose(p+(n,)) for p in permutations(range(n))))
    return x

def direct(A,B,n):
    C=A@B.conj().T
    v=round(np.trace(A.conj().T@A).real)
    p=round(np.vdot(C,C).real)
    assert p==65 and v==11
    S=[]
    for i in range(n+1):
        z=0
        for subset in combinations(range(n),i):
            L=C.reshape((3,)*(2*n))
            m=n
            for site in subset[::-1]:
                L=np.trace(L,axis1=site,axis2=site+m)
                m-=1
            z+=round(np.vdot(L,L).real)
        S.append(z)
    print("squared partial trace sums",S)
    for j in range(1,n+1):
        y=sum((-1)**i*2**(j-i)*comb(n-i,j-i)*S[i] for i in range(j+1))
        y-=comb(n-1,j)*p+comb(n-1,j-1)*(2*p-v**2)
        yield y

def audit(n):
    from math import factorial
    D=Rungs(n)
    A,B=inputs(n)
    T=raw_moments(A,B,n)
    m=np.array([T[f-2][w] for f,w in D.reps])
    for f in (2,3):
        assert np.array_equal(m[D.index[f]],T[f-2])
    L=2*factorial(n)
    assert D.normal@m==L*11**3 and not (D.eq@m).any()
    for j,v in enumerate(direct(A,B,n),1):
        assert D.target(j)@m==v*11*L
        print('level',j,'direct integer slack',v)
    blocks=0
    for tag in D.keys():
        V=D.block(*tag)
        d=len(V)
        M=mat(V.reshape(-1,D.N))*mat(m[:,None])
        X=flint.fmpz_mat(d,d,M.entries())
        assert X==X.transpose()
        poly=X.charpoly()
        assert all((-1)**(d-i)*poly[i]>=0 for i in range(d+1))
        blocks+=1
    print('all',blocks,'integer blocks PSD, moments, equalities and targets agree')
if __name__=="__main__":
    assert __debug__
    audit(4)
