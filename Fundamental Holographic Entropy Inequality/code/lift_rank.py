"""Estimate support ranks in the one-party fibre. Exploratory, exact claims need witnesses."""
from screen import *
from tightrank import pick
from signals import base,bitrows,bitvec,median
def coords(n):
    h=1<<(n-1)
    m=masks(n)
    F=[0]+masks(n-1)
    K=np.array([m.index(i|h) for i in F])
    J=np.array([0]+[m.index(i) for i in F[1:]])
    def project(A):
        B=A[:,K].copy()
        B[:,1:]-=A[:,J[1:]]
        return B
    return project
def medrows(q,limit=2300):
    n=len(q).bit_length()
    result,x=closure(q,limit)
    if result is not True:return np.empty((0,len(q)),np.int16)
    _,P,T=x
    F=[];M0=M(n)
    for i,p in enumerate(T):
        F.append(bitvec(M0[:,i]) if p is None else median(*(F[j] for j in p)))
    E=((i,j) for i,(x,y) in enumerate(P) for j in range(i)
       if (x^P[j][0]).bit_count()==(y^P[j][1]).bit_count())
    D=len(q)
    # All cut vectors are in the span, via entropy of trees joined at the roots.
    out=[]
    for i,j in E:
        out.append(F[i]^F[j])
        if len(out)>6000:
            reduced=pick(bitrows(out,D))
            out=[out[k] for k in reduced]
    return bitrows(out,D)
def run(plus=False):
    tags,X=zip(*samples())
    v,L,R,a,s,u,w,p,B=equalities()
    proj=coords(8)
    p0=np.flatnonzero(np.r_[0,np.array(v)]!=0)
    Q=np.stack([lv(v,c[:20],c[20:]) for c in X]).astype(np.int16)
    supp=np.flatnonzero(Q.any(0))
    qs=Q[:,supp].T.copy()
    t=time.monotonic()
    P=[np.empty((0,128),dtype=np.int16) for _ in tags]
    def add(A,idx):
        Z=proj(A)
        U=np.concatenate([P[idx],Z],axis=0)
        P[idx]=U[pick(U)]
    def log(key):
        print(key,'ranks',[(len(r),rank(r[:,p0])) for r in P],'time',round(time.monotonic()-t,2),flush=True)
    print(tags,flush=True)
    for mode in ['basic','star']+(['double'] if plus else []):
        if mode=='basic':gen=[np.load('tmp/basic.npy')]+[np.load(f) for f in Path('tmp').glob('treecuts?.npy')]
        if mode=='star':gen=[starset(8,3,16)[1]]
        if mode=='double':gen=twobulk(8,2,14)
        for A in gen:
            Z=A[:,supp].astype(np.int16)@qs
            assert Z.min()>=0
            for i in range(len(Q)):
                S=A[Z[:,i]==0]
                if len(S):add(S,i)
        log(mode)
    for i,tag in enumerate(tags):
        W=medrows(Q[i].tolist())
        if len(W):
            assert (W@Q[i]==0).all()
            add(W,i)
        print('med',tag,len(W),len(P[i]),rank(P[i][:,p0]),round(time.monotonic()-t,2),flush=True)
        np.save('tmp/fibre_'+tag+'.npy',P[i])
if __name__=='__main__':run(len(sys.argv)>1)
