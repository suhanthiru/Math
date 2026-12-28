"""Permutation evaluations on first derivatives at spin projectors.
Small core tables use independent formal ket and bra letters.
"""
from itertools import permutations,combinations,product,combinations_with_replacement
from math import prod,comb,factorial
from functools import cache
from time import perf_counter
from pathlib import Path
import flint
import numpy as np
P=list(permutations(range(5)))
Q={p:i for i,p in enumerate(P)}
m=np.array([[Q[tuple(p[i] for i in q)] for q in P] for p in P],'i4')
inv=np.array([Q[tuple(p.index(i) for i in range(5))] for p in P],'i4')
sw=np.array([[Q[tuple(j if t==i else i if t==j else t for t in range(5))] for j in range(5)] for i in range(5)],'i4')
perm=np.array(P,'i4')
sub=[np.flatnonzero((perm[:,h:]==np.arange(h,5)).all(1)) for h in range(6)]
fix=np.array([m[sw[p[4],4],j] for j,p in enumerate(P)],'i4')
assert all(perm[j,4]==4 for j in fix)
Prime=1000003
tmp=Path('work/jets')
def wordid(a):return a.astype('i4')@(120**np.arange(a.shape[1],dtype='i4'))
def orbs(k,active=True,kind='B'):
    a=np.array(list(combinations_with_replacement(range(120),k)),dtype='i4')
    b=wordid(a);t=b.copy()
    for p in sub[3 if (not active and kind=='A') else 4]:
        for q in ([inv[p]] if active else sub[4]):
            b=np.minimum(b,wordid(np.sort(m[p,m[a,q]],axis=1)))
    u,first,y=np.unique(b,return_index=True,return_inverse=True)
    out=np.empty(120**k,dtype='i4')
    for h in permutations(range(k)):out[wordid(a[:,h])]=y
    rep=a[first]
    assert np.array_equal(out[wordid(rep)],np.arange(len(rep)))
    return out,rep
def sample_x(k,rng,w):
    # X on H acts as columns of an isometry in the formal Hermitian metric Y^t X.
    n=2**k
    pivot=rng.permutation(n)
    x=np.zeros((n,2),dtype=np.int64);x[pivot[:2]]=np.eye(2,dtype='i8')
    choices=rng.permutation(2*(n-2))[:w-2]
    x[pivot[2+choices//2],choices%2]=rng.choice(np.array([-1,1]),len(choices))
    y=rng.integers(-2,3,size=(n,2),dtype='i8')
    y[pivot[:2]]=0
    y[pivot[:2]]=rng.integers(-2,3)*np.eye(2,dtype='i8')-x.T@y
    assert np.sum(abs(y.T@x-np.trace(y.T@x)//2*np.eye(2,dtype='i8')))==0
    return x.ravel(),y.ravel()
def evaluate(k,words,x,y,budget=2000000):
    # Tables for <y^4 z | U_pi | x^5> with qubit permutation fixed to the identity.
    letters=np.flatnonzero(x)
    d=2**(k+1)
    u=np.array(list(product(letters,repeat=5)),dtype='i4')
    assert int(abs(x).max())<=1 and int(abs(y).max())<=32
    assert len(u)*32**4*factorial(k)<2**61
    val=x[u].prod(1)
    n=len(u)
    # lookup[site, permutation, tuple] encoded by concatenating five base-d outputs.
    weight=d**np.arange(5,dtype=np.int32)
    digits=((u[:,None,:]>>np.arange(1,k+1)[None,:,None])&1)
    contrib=[(digits[:,j,:][:,perm]@weight).T.astype('i4') for j in range(k)]
    fixed=(u&1)@weight
    data=np.empty((len(words),d),dtype='i8')
    for z in range(0,len(words),max(1,budget//n)):
        h=words[z:z+max(1,budget//n)]
        idx=fixed+2*contrib[0][h[:,0]]
        for j in range(1,k):idx+=2**(j+1)*contrib[j][h[:,j]]
        V=val
        for _ in range(4):V=V*y[idx&(d-1)];idx>>=k+1
        idx+=np.arange(len(h),dtype='i4')[:,None]*d
        T=np.zeros((len(h),d),dtype='i8')
        np.add.at(T.ravel(),idx.ravel(),V.ravel())
        data[z:z+len(h)]=T
    return data
def independent(X,p=Prime):
    L=flint.nmod_mat((X%p).tolist(),p)
    A,r=L.rref()
    # Leading positions of nonzero RREF rows.
    return [next(j for j in range(A.ncols()) if A[i,j]) for i in range(r)]
def active_table(k,tries=60):
    from hilbert_spin5 import qcov
    tmp.mkdir(exist_ok=True,parents=True)
    t=perf_counter()
    O,W=orbs(k,True)
    rng=np.random.default_rng(8842)
    S=np.zeros((len(W),0),dtype='i8')
    target=qcov(k,5)
    print('start',k,len(W),target,'time',perf_counter()-t,flush=True)
    small=rng.permutation(len(W))[:min(len(W),target*3+60)]
    samples=[]
    for trial in range(tries):
        x,y=sample_x(k,rng,min(2*(2**k-1),4+trial//8))
        V=sum(evaluate(k,W[:,p],x,y) for p in permutations(range(k)))
        T=np.column_stack((S,V))
        d=independent(T[small])
        S=T[:,d]
        assert int(abs(S).max())<=20000
        print('core',k,trial,len(d),'max',abs(S).max(),'time',perf_counter()-t,flush=True)
        assert len(d)<=target
        samples.append([x,y])
        if len(d)==target:break
    assert len(d)==target
    np.savez(tmp/('active%d.npz'%k),table=S,orbit=O,words=W,samples=np.array(samples))
def show():
    for k in [1,2,3]:
        a,b=orbs(k)
        print('active',k,len(b),flush=True)
        for h in 'BA':
            if h=='A' and k==3:continue
            x,y=orbs(k,False,h)
            print('spectator',k,h,len(y),flush=True)
if __name__=='__main__':
    for k in [2,3]:active_table(k)
