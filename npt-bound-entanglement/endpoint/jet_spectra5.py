"""Spectator word bases by exact local antisymmetrizer relations."""
from jet_words5 import *
from itertools import permutations,combinations
def sign(p):return (-1)**sum(p[i]>p[j] for i,j in combinations(range(5),2))
signs=np.array(list(map(sign,P)),'i4')
def constraints(k,O,W):
    n=len(W)
    A=[]
    for i in range(k):
        for j in range(5):
            perms=np.flatnonzero(perm[:,j]==j)
            Z=np.repeat(W,24,axis=0)
            Z[:,i]=m[Z[:,i],np.tile(perms,n)]
            I=O[wordid(Z)]
            M=np.zeros((n,n),dtype='i4')
            np.add.at(M,(np.repeat(np.arange(n),24),I),np.tile(signs[perms],n))
            A.append(M[np.any(M,axis=1)])
    return np.unique(np.vstack(A),axis=0)
def spectator_table(k,kind):
    tmp.mkdir(exist_ok=True,parents=True)
    t=perf_counter()
    O,W=orbs(k,False,kind)
    M=constraints(k,O,W)
    if len(M):
        Z=flint.fmpz_mat(M.tolist())
        T,r=Z.nullspace()
        # Remove common scaling factors columnwise.
        S=np.array(T.tolist(),dtype=object)[:,:r]
        vals=[]
        from math import gcd
        for v in S.T:
            d=gcd(*(int(x) for x in v))
            vals.append([int(x)//d for x in v])
        S=np.array(vals,dtype='i8').T.copy()
        assert not np.any(M@S) and len(independent(S))==r
    else:S=np.eye(len(W),dtype='i8')
    assert int(abs(S).max())<=20000
    print(k,kind,'relations',M.shape,'basis',S.shape,'max',abs(S).max(),'time',perf_counter()-t,flush=True)
    np.savez(tmp/('spec%d%s.npz'%(k,kind)),table=S,orbit=O,words=W)
    return S
if __name__=='__main__':
    for k,h in [(1,'B'),(1,'A'),(2,'B'),(2,'A'),(3,'B')]:spectator_table(k,h)
