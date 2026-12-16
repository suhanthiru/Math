"""Screen sign-coherent lifts against small exact cut models."""
from treecuts import *
from liftlp import equalities

def candidate_files():
    return sorted(Path('tmp').glob('lives?.jsonl'))
def samples():
    seen=set()
    for path in candidate_files():
        for i,line in enumerate(path.read_text().splitlines()):
            x=tuple(json.loads(line))
            if x in seen:continue
            seen.add(x);yield path.stem+'_'+str(i),x

def twobulk(n,cap=2,maxsum=12):
    nt=n+1
    base=1+2*cap
    count=base**nt
    # first nonzero is on the left, terminal edges are disjoint
    for start in range(0,count,40000):
        I=np.arange(start,min(start+40000,count))[:,None]
        W=((I//(base**np.arange(nt)))%base).astype(np.int16)
        take=W[np.arange(len(W)),(W>0).argmax(1)]<=cap
        p=np.where(W<=cap,W,0)[take]
        q=np.maximum(W-cap,0)[take]
        sp=p.sum(1);sq=q.sum(1)
        take=(sp+sq<=maxsum)&(sp>=3)&(sq>=3)&(sp%2==sq%2)
        for h in range(1,5):
            keep=take&(sp%2==h%2)&(sp>=h+2)&(sq>=h+2)
            if keep.any():
                a,b=p[keep],q[keep]
                yield eval2(n,a,b,np.full(len(a),h,np.int16))

def perms7():
    # Re-label old tight graph witnesses and add one isolated terminal.
    # The old roles are in the order A..G,O.
    n=8
    R=[]
    for tag in [1,2]:
        rows=json.load(open(f'records/F7_entropy_{tag}.json'))
        R.extend(rows)
    A=np.zeros((len(R),256),np.int32)
    A[:,masks(7)]=R
    A[:,255-np.array(masks(7))]=R
    # representatives under old permutations found by a few symmetric invariants
    seed=[]
    seen=set()
    def key(r):
        return tuple(sorted(r))
    for i,v in enumerate(A):
        k=key(v.tolist())
        if k not in seen:seen.add(k);seed.append(i)
    A=A[seed]
    print('templates',len(seed),flush=True)
    w=M(8)
    itr=it.permutations(range(9))
    while True:
        P=np.array(list(it.islice(itr,256)))
        if len(P)==0:return
        c=w[:,P[:,:8]].transpose(1,0,2)@(1<<np.arange(8))
        yield A[:,c].reshape(-1,len(w))

def main(modes):
    samples0=list(samples())
    if not samples0:return
    tags,X=zip(*samples0)
    v,L,R,a,s,u,w,p,B=equalities()
    Q=np.stack([lv(v,c[:20],c[20:]) for c in X]).astype(np.int16)
    supp=np.flatnonzero(Q.any(0))
    U=Q[:,supp].T.copy()
    print('candidates',tags,'sparse',len(supp),flush=True)
    t=time.monotonic()
    saved=[]
    for mode in modes:
        if mode=='star':gen=[starset(8,3,18)[1]]
        if mode=='two':gen=twobulk(8,2,14)
        if mode=='perms':gen=perms7()
        if mode=='trees':gen=[np.load(p0) for p0 in Path('tmp').glob('treecuts?.npy')]
        count=0
        mini=np.full(len(Q),10000)
        neg=np.zeros(len(Q),np.int64)
        tight=np.zeros(len(Q),np.int64)
        for A in gen:
            count+=len(A)
            if A.dtype.itemsize<=2:
                S=A[:,supp].astype(np.int16)@U
            else:
                S=A[:,supp].astype(np.int64)@U
            mini=np.minimum(mini,S.min(axis=0))
            neg+=(S<0).sum(0)
            tight+=(S==0).sum(0)
            for a0 in range(len(Q)):
                bad=np.flatnonzero(S[:,a0]<0)
                if len(bad):
                    saved.extend(A[bad[:5]])
        print(mode,count,'min',mini.tolist(),'negative',neg.tolist(),'tight',tight.tolist(),'sec',time.monotonic()-t,flush=True)
        if saved:np.save(f'tmp/violations_{mode}.npy',np.unique(np.array(saved),axis=0))
if __name__=='__main__':main(sys.argv[1:])
