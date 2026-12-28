"""Check the alternating support implication of Tomar's EP3 certificate.

Only pure, untransposed 31/13 blocks are used. Column-space tests are
integer ranks in matrices with at most 81 rows. Run strict_three.py first.
"""
from strict_three import BASE,DATA,HASH,sha256
from itertools import permutations,product,combinations_with_replacement
from functools import reduce
from collections import defaultdict
import numpy as np
import flint,lzma,pickle

G=list(permutations(range(3)))
sign=lambda p:(-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
tensor=lambda factors:reduce(np.kron,factors)


def rank(A):
    if not A.size:return 0
    return flint.fmpz_mat(*A.shape,list(map(int,A.ravel()))).rank()


def matrix(A):
    return flint.fmpq_mat(*A.shape,list(map(int,A.ravel())))


def modules(data,n):
    if n==2:
        return {s:np.array(A,dtype=object) for s,A in data['aux'].items() if s.startswith('A||')}
    out={}
    for (f,lam,mu),(keys,C) in data['diagrams'][4,()].items():
        if len(lam)>3:continue
        assert f==0 and not mu
        A=np.zeros((3**4,len(keys)),dtype=object)
        for k,(pairs,top,bottom) in enumerate(keys):
            assert not pairs and not bottom and len(top)==4
            ix=sum(3**(3-i)*value for i,value in top)
            A[ix,k]=1
        out['S||f0_'+''.join(map(str,lam))+'_e']=A@np.array(C,dtype=object)
    return out


def frames(data,n):
    # Closure under simultaneous infinitesimal one-factor actions.
    # Only direct span, not irreducibility, is needed.
    D=modules(data,n)
    K=np.hstack(list(D.values()))
    L=[]
    for r in range(n):
        for s in range(n):
            if r==s:continue
            B=np.zeros((n,n),dtype=object)
            B[r,s]=1
            L.append(sum(tensor([B if i==j else np.eye(n,dtype=object)
                                 for i in range(4)]) for j in range(4)))
    while True:
        a=rank(K)
        if a==n**4:break
        V=np.hstack([K]+[B@K for B in L])
        # Rank-revealing selection of independent columns.
        U,r=flint.fmpz_mat(*V.shape,list(map(int,V.ravel()))).rref()[0::2]
        assert r>a
        j=0
        keep=[]
        for i in range(r):
            while not U[i,j]:j+=1
            keep.append(j)
            j+=1
        K=V[:,keep]
    print('span',n,a,'of',n**4)
    V={}
    for key,J in D.items():
        JJ=matrix(J)
        R=(JJ.transpose()*JJ).inv()*JJ.transpose()
        def action(p):
            Y=J.reshape((n,)*4+(-1,)).transpose(tuple(p)+(3,4)).reshape(J.shape)
            M=R*matrix(Y)
            assert all(x.q==1 for x in M.entries())
            A=np.array([int(x.p) for x in M.entries()],dtype=object).reshape(J.shape[1],-1)
            assert np.array_equal(J@A,Y)
            return A
        V[key]=[action(p) for p in G]
    return V


def check(data,row):
    S=frames(data,3)
    Q=frames(data,2)
    R={**S,**Q}
    alt={k:sum(sign(p)*B for p,B in zip(G,V)) for k,V in R.items()}
    W=defaultdict(list)
    for t in data['types']:
        if t['rows']!=[row]:continue
        assert t['kind']=='src'
        names=t['modules']
        dims=[len(R[k][0]) for k in names]
        A=np.array(t['W'],dtype=object).reshape(dims+[-1])
        for p in G:
            label=tuple(names[i] for i in p)+tuple(names[3:])
            W[label].append(A.transpose(p+(3,4)).reshape((-1,t['r'])))
    fail=0
    n=0
    total=0
    for xyz in combinations_with_replacement(S,3):
        if not any(np.any(alt[j]) for j in xyz):continue
        for q in Q:
            label=xyz+(q,)
            H=sum(tensor([R[l][i] for l in label]) for i in range(6))
            d=len(H)
            targets=[]
            for i in range(3):
                if not np.any(alt[xyz[i]]):continue
                T=tensor([alt[l] if i==j else 6*R[l][0]-alt[l] if j<3 else R[l][0]
                          for j,l in enumerate(label)])
                targets.append(H@T)
            T=np.hstack(targets)
            v=rank(T)
            if not v:continue
            A=H@np.hstack(W[label]) if W[label] else np.empty((d,0),dtype=object)
            r=rank(A)
            u=rank(np.hstack([A,T]))
            n+=1
            total+=v
            if u!=r:
                print('FAIL',label,'dim',d,'cols',r,'need',v,'missing',u-r)
                fail+=u-r
    print(row,'nonzero tuples',n,'sum target ranks',total,'missing',fail,flush=True)
    return fail


def load():
    raw=(BASE/DATA).read_bytes()
    assert sha256(raw).hexdigest()==HASH
    return pickle.loads(lzma.decompress(raw))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    data=load()
    assert sum(check(data,w) for w in ['a a a b','b b b a'])==0
