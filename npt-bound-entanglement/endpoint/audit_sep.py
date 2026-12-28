"""Second reading of separable2.npz, without importing integer_sep.

Rebuild permutations as index substitutions on basis words, contract
multipliers before summing the full symmetry group and check at three
moduli. Also test leading minors via integer fraction-free elimination.
"""
from pathlib import Path
from itertools import permutations,product,combinations_with_replacement
from functools import cache
import numpy as np

per=list(permutations('abcd'))
@cache
def local(n):
    words=list(product(range(n),repeat=4))
    op=np.zeros((24,len(words),len(words)),np.int64)
    for i,w in enumerate(words):
        for j,p in enumerate(per):
            k=words.index(tuple(w[p.index(h)] for h in 'abcd'))
            op[j,k,i]=1
    return op
@cache
def gram(n):
    H=local(n)
    return np.einsum('ijk,ljk->il',H,H)
@cache
def B(n,t):
    W=local(n).reshape([24]+[n]*8)
    def label(k):
        return ('ABCD' if k else 'abcd')[:t]+('abcd' if k else 'ABCD')[t:]
    L=np.einsum('zabcdABCD->z'+label(1)+label(0),W)
    # For physical systems keep all entries. At qubit fix the fourth to zero.
    if n==2:L=L[:,:,:,:,0,:,:,:,0]
    return L.reshape(24,n**(4-(n==2)),-1)
def left_right(a,b):
    return tuple(a['abcd'.index(h)] for h in b)
def sum_group(D,p):
    H=D+D.swapaxes(0,1)
    inv=[per.index(tuple('abcd'[u.index(j)] for j in 'abcd')) for u in per]
    H+=H[np.ix_(inv,inv,inv)]
    for where in [0,1]:
        C=np.zeros_like(H)
        for q in per:
            if q[-1]!='d':continue
            g=[per.index(left_right(t,q) if where else left_right(q,t)) for t in per]
            C+=H[np.ix_(g,g,g)]
        H=C%p
    return H
def positive(U):
    Y=U.copy();d=1
    for i in range(len(U)):
        e=Y[i,i]
        assert e>0
        X=Y[i+1:,i+1:]*e-np.outer(Y[i+1:,i],Y[i,i+1:])
        assert not np.any(X%d)
        Y[i+1:,i+1:]=X//d
        d=e
def read(D):
    k=0
    out=[]
    for j,t in enumerate(D['c']):
        R,S,T,W=[D[x+str(j)] for x in 'RSTW']
        n=W.shape[1]
        i,h=np.tril_indices(n)
        Y=np.zeros((n,n),dtype=object)
        Y[h,i]=Y[i,h]=[int(v) for v in D['y'][k:k+len(h)]]
        k+=len(h)
        positive(Y)
        out.append((int(t),R,S,T,W,Y))
    assert k==len(D['y'])
    return out
def audit(D,Q,p):
    a=gram(3);b=gram(2)
    z=per.index(tuple('dbca'))
    def outer(r,s,t):
        return np.multiply.outer(np.multiply.outer(r,s),t)
    # Explicit first-three alternator.
    Alt=(sum(a[per.index(tuple(j+'d'))] for j in ['abc','bca','cab'])
         -sum(a[per.index(tuple(j+'d'))] for j in ['acb','bac','cba']))
    H=(-int(str(D['den']))%p)*(33*outer(2*a[0]-a[z],2*a[0]-a[z],b[z])-8*outer(Alt,a[0],b[0]))
    k=0
    for r,s in combinations_with_replacement([l for l,w in enumerate(per) if w[0]=='a'],2):
        for i,w in enumerate(per):
            if w[0]=='a':continue
            q=('a',)+tuple(w[0] if x=='a' else x for x in w[1:])
            e=int(D['e'][k])%p;k+=1
            if e:H+=e*outer(a[r],a[s],2*b[i]-b[per.index(q)])
    assert k==len(D['e'])
    for t,R,S,T,W,Y in Q:
        U,V,Z=[np.einsum('ki,rkl,lj->rij',M,B(n,t),M,optimize=True)%p
               for M,n in [(R,3),(S,3),(T,2)]]
        C=(W%p)@np.asarray(Y%p,np.int64)%p@(W.T%p)%p
        r,s,h=[x.shape[1] for x in (U,V,Z)]
        C=C.reshape(r,s,h,r,s,h)
        G=np.einsum('abcdef,zcf->abdez',C,Z,optimize=True)%p
        G=np.einsum('abdez,ybe->adyz',G,V,optimize=True)%p
        G=np.einsum('adyz,xad->xyz',G,U,optimize=True)%p
        H+=G
    A=sum_group(H%p,p)
    print('modulus',p,'tests',A.size,'nonzero',np.count_nonzero(A))
    assert not A.any()
if __name__=='__main__':
    assert __debug__
    D=dict(np.load(Path(__file__).with_name('separable2.npz'),allow_pickle=False))
    Q=read(D)
    print('strict Sylvester tests',len(Q))
    for p in [65521,999983,1000003]:audit(D,Q,p)
