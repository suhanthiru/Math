"""Graph coordinates for superbalanced normals on six terminals.
The vector consists of 15 four-star evaluations divided by two, then height."""
import os
os.environ['OMP_NUM_THREADS']='1';os.environ['OPENBLAS_NUM_THREADS']='1'
from stars import *
from collections import Counter
from starfibre import permute
from lift import fmt
E=list(it.combinations(range(6),2))
W=np.array([[int(i not in p) for i in range(6)] for p in E]+[[1]*6],np.int16)
V=evalstar(5,W)
def degree(q):
    b=q@V.T
    assert (b%2==0).all()
    b=b//2
    d=b.sum(-1)-2*b[...,-1]
    assert (d%3==0).all()
    b[...,-1]=d//3
    return b
def basis():
    # Return linear inverse of the four-star coordinates.
    B=np.eye(16,dtype=np.int32)
    Z={}
    for u,(i,j) in enumerate(E):
        if j<5:Z[31^(1<<i)^(1<<j)]=-B[u]
    for u,(i,j) in enumerate(E):
        if j==5:Z[31^(1<<i)]=B[u]-sum(B[w] for w,(a,b) in enumerate(E) if b<5 and i in (a,b))
    Z[31]=sum(B[w] for w,(i,j) in enumerate(E) if j==5)-2*B[15]
    # multiply all by 2 on triple and 4-set moments for inversion only
    for k in list(Z):
        if k.bit_count()==3:Z[k]*=2
    z={i:np.zeros(16,dtype=np.int32) for i in masks(5)}
    for i in reversed(masks(5)):
        z[i]=Z.get(i,0)-sum((q for j,q in z.items() if i!=j and i&j==i),np.zeros(16,dtype=np.int32))
    return np.stack(list(z.values()),axis=1)
def HEC():
    F=np.array(json.load(open('sources/hec/data/n=5/facets.json')),np.int32)
    R=np.array(json.load(open('sources/hec/data/n=5/rays.json')),np.int32)
    perms=np.stack([permute(5,p) for p in it.permutations(range(6))])
    Q=[];tags=[]
    for i,q in enumerate(F):
        if i==2:continue
        a=np.unique(q[perms],axis=0)
        Q.append(a);tags.extend([i]*len(a))
    Q=np.vstack(Q)
    B=degree(Q)
    print('generators',len(Q),Counter(tags),flush=True)
    D=basis()
    print('basis error',np.max(abs(B@D-2*Q)),flush=True)
    assert (B@D==2*Q).all()
    S=[];T=[];keep=[]
    for i,s in enumerate(R):
        A=np.unique(s[perms],axis=0)
        A2=A@D.T
        g=np.gcd.reduce(A2,axis=1)
        if not g[0]:continue
        H=A2//g[:,None]
        M=H@B.T
        assert M.min()>=0
        t=np.flatnonzero(M[0]==0)
        r=np.linalg.matrix_rank(B[t])
        level=np.gcd.reduce(M[0])
        print('ray',i,len(A),'gcd',level,'rank',r,'tight',len(t),'costs',dict(Counter((M[0]//level).tolist())),'row',H[0].tolist(),flush=True)
        if r==15:
            T.extend([i]*len(H));S.extend(H);keep.extend(A)
    H,u=np.unique(S,return_index=True,axis=0)
    S=np.stack(keep)[u];T=np.array(T)[u]
    print('final',H.shape,Counter(T),flush=True)
    A=H@B.T
    G=np.gcd.reduce(A,axis=1)
    M=A//G[:,None]
    np.savez('tmp/hec5.npz',Q=Q,D=D,B=B,H=H,M=M,G=G,F=tags,R=T,S=S)
if __name__=='__main__':HEC()
