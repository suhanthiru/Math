"""Include the 00001 tensor as a new column in the spectator derivative tests."""
from phys_certificate5 import *
import jet_lower5 as jet
from jet_spectra5 import signs
@cache
def local_words(p):
    A=model(3,5)
    assert A.P==tuple(jet.P)
    # Trace of a symmetric moment against a word. W_a is the path weight.
    B=Mat(A.M)
    for i,(L,a,b) in enumerate(A.tags):
        for j in range(B.ncols()):B[i,j]*=A.w[L][a]
    U,h=int_mat(B.transpose())
    assert gcd(h,p)==1
    return ((U[:,inputs()]%p)*pow(h,-1,p))%p
@cache
def first_special(p):
    u=tensor(p)
    T=np.sort(np.indices((41,41,41),dtype='i4').reshape(3,-1),axis=0)
    J=nreg(4)+np.arange(61)[:,None]*nreg(3)+rank_sorted(T)[None,:]
    return u[J].reshape(61,41,41,41)
def extra_third(W,p,abc=(0,1,4)):
    v=np.zeros(len(W),'i8')
    keep=jet.perm[W[:,4],4]==4
    if not keep.any():return v
    A=local_words(p)
    S=first_special(p)
    V=W[keep]
    alts=[j for j in range(120) if all(jet.perm[j,r]==r for r in range(5) if r not in abc)]
    assert len(alts)==6
    X=sum(int(signs[j])*A[jet.m[V[:,0],j]] for j in alts)%p
    assert not X[:,:41].any() and 61*p*p<2**62
    D,idx=np.unique(X[:,41:],axis=0,return_inverse=True)
    Z=((D@S.reshape(61,-1))%p)[idx]
    for h in range(1,4):
        Z=np.einsum('ij,ijk->ik',A[V[:,h],:41],Z.reshape(len(V),41,-1))%p
    v[keep]=Z.ravel()
    return v
def independence(seed=45614,bs=180,k=3):
    t=perf_counter();p=jet.Prime
    assert fmpz(p).is_prime()
    rng=np.random.default_rng(seed)
    E=jet.sample_eq(rng)
    J=jet.independent(E.T)
    assert len(J)==190
    R=[E[J]]
    col=[np.zeros(len(J),'i8')]
    for j in range(k+2):
        W=rng.integers(0,120,size=(bs,5),dtype='i4')
        fn=jet.third if j<k else jet.annihilate
        Y=np.column_stack([fn(m,l,W) for m in (1,2,3) for l in jet.letters(m)])
        if j<k:col.append(extra_third(W,p))
        R.append(Y)
        if j==k-1:
            T=np.vstack(R);v=np.concatenate(col)
            r=jet.modulo(T)
            s=jet.modulo(np.column_stack([T,v]))
            print('seed',seed,'equations + alternators',T.shape,'nonzero new column',np.count_nonzero(v),'ranks',r,s,'sec',round(perf_counter()-t,2),flush=True)
            assert s==r+1
    a=jet.modulo(np.vstack(R))
    print('all tests base rank',a,'augmented rank',a+1,'joint kernel lower bound',1756+a+1-190,'sec',round(perf_counter()-t,2),flush=True)
    assert a>=760
if __name__=='__main__':
    independence()
    independence(seed=71062,bs=160,k=4)
