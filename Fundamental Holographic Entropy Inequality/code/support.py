"""Search the face of a known valid normal. Generated graphs are always rechecked."""
from stars import *
from fastmed import fast,weight_table
from treecuts import evaltree,graph
from tightrank import pick,rank
from rank import flowcut,check
from lift import fmt
import sympy as sp

def trees(q):
    n,L,R=terms(q)
    rc,(k,P,parents)=fast(q,verbose=True)
    assert rc
    T=[]
    for i,p in enumerate(parents):T.append(i if p is None else tuple(T[j] for j in p))
    F,A=map(np.stack,zip(*(evaltree(n,t) for t in T)))
    assert not (A@q).any()
    assert k<=3000
    h=np.flatnonzero(q)
    R=[];GS=[]
    Q=np.array(q,dtype=np.int32)
    for i in range(k):
        if not i:continue
        rows=(F[i]^F[:i])
        js=np.flatnonzero(rows[:,h]@Q[h]==0)
        if not len(js):continue
        r=rows[js]+A[js]+A[i]
        R.append(r)
        GS.extend((i,j) for j in js)
    def model(g):
        a,b=GS[g]
        return graph(n,(T[a],T[b]))
    return np.vstack(R),model

def null(E):
    return np.asarray([[int(x) for x in (v*math.lcm(*(int(a.q) for a in v)))] for v in sp.Matrix(E.tolist()).nullspace()],np.int64)
class Picker:
    def __init__(self,tag,q):
        self.q=q;self.n=len(q).bit_length()
        self.tag=tag
        self.used=[];self.G=[]
        self.a=np.zeros((0,len(q)))
        self.ax=np.flatnonzero(q)
    def add(self,R,model):
        if len(self.G)>=len(self.q)-1:return
        assert not (R@np.asarray(self.q)).any()
        for i in range(0,len(R),1024):
            W=R[i:i+1024].astype(float)
            ix=pick(W-W@self.a.T@self.a,tol=1e-6)
            if not len(ix):continue
            self.G.extend(model(i+j) for j in ix)
            self.used.extend(R[i+ix])
            self.a=np.linalg.qr(np.asarray(self.used,dtype=float).T,mode='reduced')[0].T.copy()
        print(self.tag,'rows',len(R),'rank',len(self.G),'support deficiency',len(self.ax)-rank(np.asarray(self.used)[:,self.ax]),flush=True)
    def save(self):
        U=np.asarray(self.used,dtype=np.int64)
        N=null(U)
        assert not (N@U.T).any()
        assert len(N)==len(self.q)-len(U)
        Z=null(U[:,self.ax])
        for a in Z:
            q=np.zeros(len(self.q),int);q[self.ax]=a
            print('on support',fmt(q.tolist()),flush=True)
        print('flexible',len(N),'on support',len(Z),'total',int(np.any(N,axis=0).sum()),flush=True)
        np.savez(f'tmp/basis{self.tag}.npz',basis=N,axes=self.ax,support=Z,rows=U)
        Path(f'tmp/basis{self.tag}.json').write_text(json.dumps(dict(parties=self.n,graphs=self.G)))
        if len(self.G)==len(self.q)-1:
            check(self.G,self.n,self.q)
            print('PASS',self.tag,flush=True)
def run(tag):
    v=hipvec(tag.replace('p',"'"))
    p=Picker(tag,v);n=p.n
    R,model=trees(v)
    p.add(R,model)
    W,S=starset(n,4,20)
    k=np.flatnonzero(S@np.array(v,np.int32)==0)
    p.add(S[k],lambda i:graphstar(n,W[k[i]]))
    for f in Path('certificates').glob('*_tight*.json'):
        G=json.load(open(f))['graphs']
        name=f.stem.replace('tight','entropy')
        if not Path('records/'+name+'.json').exists():continue
        R=np.array(json.load(open('records/'+name+'.json')))[:len(G)]
        if R.shape[1]!=len(v):continue
        l=np.flatnonzero(R@np.array(v)==0)
        if len(l):p.add(R[l],lambda i:G[l[i]])
    p.save()
if __name__=='__main__':
    for tag in sys.argv[1:]:run(tag)
