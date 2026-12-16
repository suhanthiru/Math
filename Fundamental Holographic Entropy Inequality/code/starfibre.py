"""Explore candidate normals with a lattice obstruction at a tight star.
Symmetry acts only as a source of candidate inequalities, never on maps."""
from stars import *
from centrefibre import score,normalize
from fastmed import fast,weight_table
from treecuts import witness
from lift import fmt
from scipy.optimize import milp,Bounds,LinearConstraint,linprog
from scipy.sparse import csr_matrix
import warnings
warnings.filterwarnings("ignore",message='Unrecognized options')
def permute(n,p):
    full=(1<<(n+1))-1
    ix={m:i for i,m in enumerate(masks(n))}
    def image(m):
        z=sum(1<<p[j] for j in range(n+1) if m>>j&1)
        return z^full if z>>n else z
    return np.array([ix[image(m)] for m in masks(n)],np.int32)
def cells(n,gens):
    perms=[permute(n,p) for p in gens]
    L=len(masks(n));lo=np.arange(L)
    while True:
        y=lo.copy()
        for p in perms:lo=np.minimum(lo,y[p])
        if (lo==y).all():break
    return [np.flatnonzero(lo==k) for k in sorted(set(lo))]
def generated(n,items):
    def trans(C):
        p=np.arange(n+1)
        for cycle in C:
            t=list(cycle)
            p[t]=t[1:]+t[:1]
        return p
    return [trans(x) for x in items]
def symmetric(n,blocks):
    return generated(n,[[[a,b]] for g in blocks for a,b in zip(g,g[1:])])
def geometry(w,T,gens,force=None,signed=True,ban=(),flip=0):
    n=len(w)-1
    B=M(n)
    u=B@np.array(w,dtype=np.int16)
    W=sum(w);assert W%2==0
    tight=(2*u==W)
    odd=((B[:,T].sum(1)+flip)%2==1)
    large=(2*u>W)
    k=(odd&large).astype(np.int16)
    star=np.minimum(u,W-u)
    bell=np.stack([B[:,i]^B[:,j] for i,j in it.combinations(range(n+1),2)])
    allC=cells(n,gens)
    rows=[];coeff=[];sw=[];forced=None
    for c in allC:
        if any(i in ban for i in c):continue
        assert len(set(star[c]))==1
        U=np.zeros(len(B),dtype=np.int16);U[c]=1
        if star[c[0]]==min(w) and min(w)>0 and min(masks(n)[c[0]].bit_count(),n+1-masks(n)[c[0]].bit_count())==1:
            pos=False
        else:pos=True
        neg=not (tight[c[0]] and odd[c].any())
        if not signed and tight[c[0]] and neg:pos=False
        if force is not None and force in c:
            forced=len(rows);neg=False
            assert pos and tight[c[0]] and odd[c].any()
        if pos:rows.append(U);coeff.append(len(c));sw.append(1)
        if neg:rows.append(-U);coeff.append(len(c));sw.append(-1)
    Q=np.stack(rows)
    A=np.vstack([bell,star])@Q.T
    return Q,A,k@Q.T,forced
def parity_witness(q,w):
    # Enumerate T among named terminals. For a positive odd tie, choose it
    # or omit it to make the sum of required overlap parities odd.
    n=len(w)-1;u=M(n)@np.asarray(w)
    z=np.array(q)
    assert np.minimum(u,sum(w)-u)@z==0
    for flip in (0,1):
        for m in masks(n):
            T=[i for i in range(n) if (m>>i)&1]
            odd=(M(n)[:,T].sum(1)+flip)%2
            J=odd*(2*u==sum(w))
            if (J*z<0).any():continue
            delta=int((odd*(2*u>sum(w)))@z)
            if delta%2==1:return T,flip,None
            candidates=np.flatnonzero((J*z)%2)
            if len(candidates):return T,flip,int(candidates[0])
    return
def tests(n=7):
    W,T=starset(n,3,16)
    small=(W.sum(1)<=6)&(W.max(1)<=2)
    a=[T[~small]]
    if n==7:
        a.extend([np.array(json.load(open('records/F7_entropy_1.json')),np.int16)])
        for f in Path('tmp').glob('tf_*.npy'):a.append(np.load(f))
    for path in Path('tmp').glob('*negative.json'):
        h=json.load(open(path))['entropy']
        if len(h)==2**n-1:a.append(np.array([h]))
    return T[small],np.vstack(a)
def tight_rank(q,rc=None):
    # rank of the trees built from the first representative of each profile
    from signals import bitvec,bitrows,median
    from tightrank import rank
    from labels import size
    n,L,R=terms(q)
    if rc is None:rc=fast(q)
    if not rc[0]:return
    m,P,T=rc[1]
    X=np.asarray([a for a,b in P],np.uint64)
    Y=np.asarray([b for a,b in P],np.uint64)
    F=[];MM=M(n)
    for i,p in enumerate(T):F.append(bitvec(MM[:,i]) if p is None else median(*(F[j] for j in p)))
    F=bitrows(F,len(q)).astype(np.uint8)
    r=len(q);G=np.zeros((r,r))
    small=max(sum(a for _,a in S) for S in (L,R))<=64
    def weighted(U,K):
        mat=weight_table(K)
        return sum(mat[j,(U>>(8*j))&255] for j in range((len(K)+7)//8))
    for i in range(0,m,40):
        h=np.arange(i,min(i+40,m))
        if small:tight=np.bitwise_count(X[h,None]^X[None,:])==np.bitwise_count(Y[h,None]^Y[None,:])
        else:tight=weighted(X[h,None]^X[None,:],L)==weighted(Y[h,None]^Y[None,:],R)
        U,V=np.nonzero(tight&(h[:,None]>np.arange(m)))
        for j in range(0,len(V),10000):
            V0=V[j:j+10000];U0=h[U[j:j+10000]]
            S=(F[V0]^F[U0]).astype(float)
            G+=S.T@S
    indices=np.flatnonzero(q)
    return [m,len(L),size(L,False),size(R),int(np.linalg.matrix_rank(G,tol=1e-6)),len(indices)-int(np.linalg.matrix_rank(G[np.ix_(indices,indices)],tol=1e-6))]
class Finder:
    def __init__(self,tag,n=7):
        self.n=n
        self.init,self.other=tests(n)
        self.tag=tag
        self.file=Path(f'tmp/star_{tag}.jsonl')
        self.prev=set()
        if self.file.exists():
            for line in self.file.read_text().splitlines():
                u=json.loads(line);self.prev.add(tuple(u['q']))
        self.found=set();self.extra=[]
        self.now=time.monotonic()
        self.rng=np.random.default_rng(10661+sum(map(ord,tag)))
    def run(self,w,T,gens,label,steps=20,force=None,signed=True,integer=0,timeout=6,ban=(),flip=0):
        n=len(w)-1
        Q,A,b,f=geometry(w,T,gens,force,signed,ban,flip)
        k=len(Q)
        print('start',label,'variables',k,'dimension',k-np.linalg.matrix_rank(A),'seconds',round(time.monotonic()-self.now,2),flush=True)
        if force is None:
            if np.linalg.matrix_rank(np.vstack([A,b]))==np.linalg.matrix_rank(A):
                print('parity row dependent',flush=True);return
            # either parity sign can be targeted by a mixed integer problem
        h=np.abs(Q).sum(1).astype(int)
        MM=self.other.astype(float)
        U=MM@Q.astype(float).T
        C=[self.init@Q.T];mark=0
        rng=self.rng
        lo=np.zeros(k);hi=np.full(k,np.inf)
        if f is not None:lo[f]=hi[f]=1
        active=np.zeros(len(MM),bool)
        cnt=0
        for i in range(steps):
            # favor short formulas and tightness on positive combinations of tests
            mode=i%5
            if mode==0:cost=h*(1+rng.random(k)*.15)
            else:
                cost=h*(.06+rng.random(k)**(1+mode))
                if mode<4:
                    ix=rng.choice(len(U),size=2**mode)
                    cost+=rng.random()*(U[ix].mean(0))
            if not i:cost=h.copy()
            for it0 in range(100):
                if mark<len(self.extra):
                    C.append(np.stack(self.extra[mark:])@Q.T);mark=len(self.extra)
                B=np.vstack(C+[U[active]])
                if integer or f is None:
                    if f is not None:
                        result=milp(cost,integrality=1,bounds=Bounds(lo,hi),constraints=[LinearConstraint(A,0,0),LinearConstraint(csr_matrix(B),0,np.inf)],options=dict(time_limit=timeout,threads=1))
                    else:
                        Ap=np.zeros((len(A)+1,k+1));Ap[:-1,:k]=A;Ap[-1,:k]=b;Ap[-1,-1]=-2
                        bb=np.zeros(len(A)+1);bb[-1]=1
                        result=milp(np.r_[cost,0],integrality=1,
                             bounds=Bounds(np.r_[lo,-np.inf],np.r_[hi,np.inf]),
                             constraints=[LinearConstraint(Ap,bb,bb),LinearConstraint(csr_matrix(np.column_stack([B,np.zeros(len(B))])),0,np.inf)],
                             options=dict(time_limit=timeout,threads=1))
                else:
                    result=linprog(cost,-B,np.zeros(len(B)),A_eq=A,b_eq=np.zeros(len(A)),bounds=np.stack([lo,hi],axis=1),options=dict(time_limit=timeout,threads=1))
                if result.x is None:
                    if result.status==2:
                        print('infeasible',i,it0,'active',int(active.sum()),'time',round(time.monotonic()-self.now,2),flush=True);return
                    break
                x=result.x[:k];gap=U@x
                bad=np.flatnonzero(gap<-1e-5)
                if len(bad):
                    active[bad[np.argsort(gap[bad])[:40]]]=1
                    continue
                q=normalize(x@Q)
                if not q:break
                mag=sum(-a for a in q if a<0)
                cnt+=1
                if mag>400 or not parity_witness(q,w):break
                if max(sum(x*s>0 for x in q) for s in (1,-1))>64:break
                rc=fast(q,6000)
                if rc[0] is False:
                    _,e=witness(q,rc)
                    key=e.tobytes()
                    if key in self.found:raise ValueError('duplicate bad tree')
                    self.found.add(key);self.extra.append(e.astype(np.int32))
                    continue
                if not rc[0]:break
                if tuple(q) in self.prev:break
                self.prev.add(tuple(q))
                if not parity_witness(q,w):break
                z=tight_rank(q,rc)
                print('point',label,i,'score',z,'mag',mag,'id',len(self.prev),'sec',round(time.monotonic()-self.now,3),flush=True)
                with self.file.open('a') as file:print(json.dumps(dict(q=q,w=w,label=label,score=z)),file=file)
                break
        if self.extra:np.save(f'tmp/starmore_{self.tag}.npy',np.stack(self.extra))
        print('done',cnt,'cuts',int(active.sum()),len(self.extra),'sec',round(time.monotonic()-self.now,2),flush=True)
def uniform(tag,steps=10,integer=0):
    n=7
    F=Finder(tag)
    w=[1]*8
    for t,s in [(4,1),(3,1),(3,3)]:
        T=list(range(t))
        p=T[:s]+list(range(t,t+4-s))
        blocks=[T[:s],T[s:],list(range(t,t+4-s)),list(range(t+4-s,8))]
        j=masks(n).index(sum(1<<i for i in p))
        for k in [0,1,2,3]:
            if k==0:G=symmetric(n,blocks)
            if k==1:G=symmetric(n,blocks[1:-1])
            if k==2:G=generated(n,[[x] for x in blocks if len(x)>=2])
            if k==3:G=[]
            F.run(w,T,G,f'u{t}{s}{k}',steps,j,integer=integer)
    for t in (4,3):
        T=list(range(t))
        for k,G in enumerate([symmetric(n,[T,list(range(t,8))]),symmetric(n,[T[:t-1],list(range(t,7))]),symmetric(n,[T[:2],list(range(t,t+2)),list(range(t+2,8))])]):
            F.run(w,T,G,f'v{t}{k}',steps,integer=1)
if __name__=='__main__':uniform(sys.argv[1],*map(int,sys.argv[2:]))
