"""Incremental span tests and witness selection. Floating screens for exploration."""
from complete_center import *
from scipy.linalg import qr,svd
from screen import twobulk
from treecuts import cut,graph,oldtree
from verify import read
def pick(R,tol=1e-7):
    if len(R)==0:return []
    mat=np.asarray(R,dtype=float).T
    a,b=qr(mat,mode='r',pivoting=True,check_finite=False)
    return b[:int((abs(np.diag(a))>tol).sum())]
def info(Q,R):
    ix=np.flatnonzero(Q)
    n=len(Q).bit_length()
    supdim=rank(R[:,ix])
    return (len(R),rank(R),len(ix)-supdim)
def compact(A):
    return A[pick(A)]
def fullmed(q,limit=3500):
    from closure import closure
    rc,(size,P,parents)=closure(q,limit)
    print('forced points',len(P),rc,flush=True)
    n=len(q).bit_length()
    F=[None]*len(P)
    rows=[];trees=[]
    ids=[]
    for i,prev in enumerate(parents):
        F[i]=i if prev is None else tuple(F[z] for z in prev)
        x,y=P[i]
        for j in range(i):
            a,b=P[j]
            if (x^a).bit_count()==(y^b).bit_count():
                rows.append(cut(n,(F[i],F[j])))
                trees.append((i,j))
        if len(rows)>10000:
            sel=pick(rows)
            rows=[rows[k] for k in sel];trees=[trees[k] for k in sel]
    sel=pick(rows)
    return np.stack([rows[k] for k in sel]),[graph(n,[F[i],F[j]]) for i,j in (trees[k] for k in sel)]
def assess(q):
    n=len(q).bit_length()
    A=fullmed(q)
    print('med',info(q,A[0]),flush=True)
    W,S=starset(n,3,14)
    old=compact(S[fastfilter(q,S)==0])
    print('star',info(q,old),flush=True)
    R=compact(np.vstack([A[0],old]))
    print('both',info(q,R),flush=True)
    if n==7:
        for S in twobulk(n,2,14):
            tight=S[fastfilter(q,S)==0]
            if len(tight):R=compact(np.vstack([R,tight]))
        print('two',info(q,R),flush=True)
    d=R.shape[1]-len(R)
    if d>1:
        V=svd(R.astype(float),full_matrices=True)[2][-d:]
        support=np.abs(V).max(0)>1e-6
        active=[''.join('ABCDEFGH'[i] for i in range(n) if m>>i&1) for m,a,b in zip(masks(n),support,q) if a and not b]
        print('off support',len(active),active[:30],flush=True)
    return R

if __name__=='__main__':
    for tag in sys.argv[1:]:
        s=read('tmp/comp'+tag.replace("'","p")+'.json.gz')
        t=time.monotonic()
        R=assess(s['vector'])
        print(tag,round(time.monotonic()-t,2),flush=True)
        np.save('tmp/rank_comp'+tag.replace("'","p")+'.npy',R)
