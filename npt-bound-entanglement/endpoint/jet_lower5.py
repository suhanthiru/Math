"""Independent modular ranks of linear tests on spectator derivatives."""
from jet_upper5 import *
def shifted_active(W,letter):
    k=W.shape[1]-1
    O,T=data(k)
    if letter=='A':W=m[inv[W],taus]
    return T[O[wordid(rel(W))]]
def shifted_spec(W,letter):
    # Lift each qubit diagram formula with the same coefficients to qutrits.
    k=W.shape[1]
    O,T=data(k,letter)
    Z=np.zeros((len(W),T.shape[1]),dtype='i8')
    F=fix[W]
    # The fixed-slot coefficient must use dimension TWO for every placement.
    for mask in product([0,1],repeat=k):
        h=np.array(mask,bool)
        G=F.copy()
        G[:,h]=W[:,h]
        c=2**(W[:,~h]==F[:,~h]).sum(1)
        V=T[O[wordid(G)]]
        Z+=((-1)**sum(mask))*c[:,None]*V
    return Z
def letters(k):return 'B' if k==1 else 'AB'
def rowspace(k,l):
    return data(k)[1].shape[1]*data(4-k,l)[1].shape[1]
def annihilate(k,letter,W):
    # (I-S_45) U_pi (I-S_45), followed by the inverse spin operation.
    d=data(k)[1].shape[1];e=data(4-k,letter)[1].shape[1]
    Z=np.zeros((len(W),d,e),dtype='i8')
    for g,h in product([0,1],repeat=2):
        V=m[g*taus,m[W,h*taus]]
        c=(-1)**(g+h)
        for invV in (V,inv[V]):
            for j in ([3] if letter=='B' else range(4)):
                Q=m[sw[j,3],invV]
                for I in combinations(range(4),k):
                    rest=[i for i in range(4) if i not in I]
                    A=shifted_active(Q[:,I+(4,)],letter)
                    B=shifted_spec(Q[:,rest],letter)
                    Z+=c*A[:,:,None]*B[:,None,:]
    return Z.reshape(len(W),-1)
def third(k,letter,W,abc=(0,1,4)):
    # Right multiplication by the three-slot alternator on physical site 0.
    from jet_spectra5 import signs
    alts=[p for p in KQ if all(perm[p,r]==r for r in range(5) if r not in abc)]
    d=data(k)[1].shape[1];e=data(4-k,letter)[1].shape[1]
    Z=np.zeros((len(W),d,e),dtype='i8')
    for I in combinations(range(1,4),k):
        rest=[i for i in range(4) if i not in I]
        for reverse in [False,True]:
            X=inv[W] if reverse else W
            for j in ([3] if letter=='B' else range(4)):
                R=sw[j,3]
                A=active_eval(m[R,X[:,I+(4,)]],letter)
                B=np.zeros((len(W),e),dtype='i8')
                for p in alts:
                    H=X[:,rest].copy()
                    H[:,0]=m[inv[p],H[:,0]] if reverse else m[H[:,0],p]
                    B+=signs[p]*spect_eval(m[R,H],letter)
                Z+=A[:,:,None]*B[:,None,:]
    return Z.reshape(len(W),-1)
def gen_euler(k,letter,mode,X):
    if k==1 or (mode=='g' and letter=='B'):return np.zeros((len(X),rowspace(k,letter)),dtype='i8')
    V,J=loworbs(k,mode,True)
    W,K=loworbs(4-k,mode,False)
    Z=np.zeros((len(X),data(k)[1].shape[1],data(4-k,letter)[1].shape[1]),dtype='i8')
    for rev in used_rev(mode,letter):
        A,B=raw_piece(k,mode,letter,rev)
        for I in combinations(range(4),k):
            rest=[i for i in range(4) if i not in I]
            a=J[keyid(X[:,I+(4,)],mode,True)]
            b=K[keyid(X[:,rest],mode,False)]
            Z+=A[a,:,None]*B[b,None,:]
    return Z.reshape(len(X),-1)
def modulo(A):return flint.nmod_mat((A%Prime).tolist(),Prime).rank()
def sample_eq(rng,amount=420):
    P=[]
    for mode in 'abg':
        X=loworbs(4,mode,True)[0]
        X=X[rng.choice(len(X),size=amount,replace=False)]
        P.append(np.column_stack([gen_euler(k,l,mode,X) for k in (1,2,3) for l in letters(k)]))
    D=np.vstack(P)
    return D
def test(n=1260,seed=45614,bs=180):
    t=perf_counter()
    rng=np.random.default_rng(seed)
    E=sample_eq(rng)
    ids=independent(E.T)
    print('equations',E.shape,'rank',len(ids),'time',perf_counter()-t,flush=True)
    Z=[E[ids]]
    for h in range(0,n,bs):
        W=rng.integers(0,120,size=(min(bs,n-h),5),dtype='i4')
        fn=third if h<360 else annihilate
        Y=np.column_stack([fn(k,l,W) for k in (1,2,3) for l in letters(k)])
        Z.append(Y)
        d=modulo(np.vstack(Z))
        print('extra',h+len(W),'rank',d,'lower increment',d-190,'time',perf_counter()-t,flush=True)
        if d==760:break
    return d
if __name__=='__main__':
    v=test()
    assert v==760
