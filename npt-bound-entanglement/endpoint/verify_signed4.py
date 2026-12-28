"""Exact proof for the difference of two dyads on four qutrits.
Uses no discovery code or floating point arithmetic. Run with assertions."""
from verify_single import *
from itertools import combinations
from integer_bell import GROUPS

@cache
def orbits(f):
    A=np.array(monomials(24,4),dtype=np.int32)
    H=24**np.arange(3,-1,-1,dtype=np.int32)
    L=[p for p in PER if all((i<f)==(a<f) for i,a in enumerate(p))]
    G=tuple(list(range(f,4))+list(range(f)))
    # A letter exchange for equal counts must act on both sides.
    ext=(PER[0],G) if f==2 else (PER[0],)
    key=A@H
    for p,q,t,b in product(L,L,ext,[False,True]):
        a=ib.comp(p,t);z=ib.comp(ib.inverse(t),q)
        tab=np.array([PER.index(ib.comp(a,ib.comp(ib.inverse(x) if b else x,z))) for x in PER],np.int32)
        key=np.minimum(key,np.sort(tab[A],axis=1)@H)
    return np.unique(key,return_inverse=True)[1].ravel()

def emit4(out,f,T,A):
    np.add.at(out[f],orbits(f),substitute(T[:,None],A)[:,0])

def loadtests(data,z,den):
    L=[[] for _ in GROUPS]
    offset=0
    for j,row in enumerate(data['labels']):
        i,*a=map(int,row)
        assert 0<=i<len(GROUPS) and len(a)==4
        W=data['W%d'%j]
        assert W.dtype==np.int64 and W.ndim==2
        r=W.shape[1]
        assert r>0
        k=r*(r+1)//2
        P=posmat(z[offset:offset+k],r,den)
        L[i].append((a,W,P))
        offset+=k
    log('positive blocks',sum(len(l) for l in L),'entries',offset)
    return L,offset

def info(axes,a,W,P,n):
    assert all(0<=i<len(axes) for i in a)
    d=[axes[i][0].shape[1] for i in a]
    s=[axes[i][1].start for i in a]
    h=prod(d)
    assert W.shape[0]==n*h
    I=np.flatnonzero(np.any(W,axis=1))
    U=M(W[I].tolist())
    Y=U*P*U.transpose()
    return d,s,I//h,np.array(np.unravel_index(I%h,d)),np.asarray(Y.tolist(),dtype=object)
def gramterms(out,L,R):
    for g,words in enumerate(GROUPS):
        c=sum(x.isupper() for x in words[0])
        axes=R[3,c]
        group=[info(axes,a,W,P,len(words)) for a,W,P in L[g]]
        for u,v in product(range(len(words)),repeat=2):
            T=np.zeros(len(monomials(23,4)),dtype=object)
            for d,s,i,t,Y in group:
                x=np.flatnonzero(i==u);y=np.flatnonzero(i==v)
                if not len(x) or not len(y):continue
                ids=tuple(z[x,None]*a+z[None,y]+b for a,b,z in zip(d,s,t))
                np.add.at(T,sort_rows(23)[ids].ravel(),Y[np.ix_(x,y)].ravel())
            f,idx=ib.rule(words[u],words[v])
            if np.any(T):emit4(out,f,T,ib.grammap(R,3,c,idx))
        log('group',g,'words',words,'blocks',len(group))

def goal4(out,den):
    G=ib.gram(3)
    # Subtract 6^4 times the quadratic defect multiplied by (x*x+y*y)^2,
    # divided by two by the letter exchange.
    for f,j,k in [(4,1,1),(3,1,2),(3,3,-2),(2,1,1),(2,2,-2)]:
        a=list(range(4));a[0],a[j]=a[j],a[0]
        b=PER.index(tuple(a))
        t=np.array([-Z(den*1296*k*comb(4,i)*2**i*(-1)**i) for i in range(5)],dtype=object)
        t[0]=0
        emit4(out,f,t,G[[0,b]].T)
    # The qubit label of the purification of |C| is tested with identity.
    # Sum over binary words, taking one per complementary pair.
    H=[p for p in PER if p[-1]==3]
    t=np.zeros(len(monomials(3,4)),dtype=object)
    t[monomials(3,4).index((0,1,2,2))]=Z(den)
    for f in (2,3,4):
        for a in combinations(range(4),f):
            if f==2 and 0 not in a:continue
            z=tuple(a)+tuple(i for i in range(4) if i not in a)
            A=0;S=0
            for p in H:
                j=PER.index(ib.comp(ib.inverse(z),ib.comp(p,z)))
                A=A+(-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])*G[j]
                S=S+G[j]
            emit4(out,f,t,np.stack([A,6*G[0]-A,S],axis=1))

def orthterms(out,tags,y):
    assert len(tags)==len(y)
    A=ib.gram(3)
    for tag,k in zip(tags,y):
        f,*v=map(int,tag)
        assert f in (2,3,4) and len(v)==4 and all(0<=i<24 for i in v)
        assert any((i<f)!=(j<f) and all(PER[r][i]==j for r in v)
                   for i,j in product(range(4),repeat=2))
        t=np.zeros(len(monomials(4,4)),dtype=object)
        t[monomials(4,4).index((0,1,2,3))]=Z(k)
        emit4(out,f,t,A[v].T)
def verify(file):
    assert __debug__
    log('input',file,'sha256',hashlib.sha256(file.read_bytes()).hexdigest())
    data=dict(np.load(file,allow_pickle=False))
    z,den,u,v=coefficients(data)
    assert u==v==1 and den>0 and int(data['margin'])==1296
    log('denominator bits',den.bit_length())
    L,j=loadtests(data,z,den)
    R=ib.readbases(data)
    out={f:np.zeros(int(orbits(f).max())+1,dtype=object) for f in (2,3,4)}
    goal4(out,den)
    orthterms(out,data['eq'],z[j:])
    log('O equations',len(z)-j)
    gramterms(out,L,R)
    for f,y in out.items():log('group f',f,'orbits',len(y),'nonzero',np.count_nonzero(y))
    assert all(not np.any(y) for y in out.values())
    log('verified 16 q4(C) >= (Tr C)^2 + ||C||_1^2 D(a) for Hermitian C of opposite signs')
if __name__=='__main__':
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('signed4.npz'))
