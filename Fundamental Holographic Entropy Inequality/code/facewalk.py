"""Explore the piecewise-linear zero set of a valid normal by unit edge moves."""
from wstrong import *
import itertools, time
libmark=ct.CDLL(str(Path('tmp/wface.dll').resolve()))

def mark(n,g,Ms):
    m=g['vertices']
    E=np.array(g['edges'],np.int32)
    cut=np.zeros(len(Ms),np.int32)
    Z=np.empty((m,len(Ms)),np.int8);sub=np.empty((len(E),len(Ms)),np.int8)
    assert m<64 and Ms.dtype==np.int32
    assert libmark.marked(n,m,len(E),pt(E),len(Ms),pt(Ms),pt(cut),pt(Z),pt(sub))==0
    return cut,Z,sub

def trial(g,n=8):
    m=g['vertices'];I=np.asarray(masks(n),np.int32)
    e,Z,W=mark(n,g,I)
    Y,s=states(g,n)
    assert np.all(Y==Z) and np.all(e==s)
    for j,(x,y,w) in enumerate(g['edges']):
        E=g['edges'][:];E[j]=[x,y,w-1]
        r=flowcut(dict(vertices=m,edges=E),n)
        assert (W[j]==e-r).all()
    print('marked',m,len(W),flush=True)
def change(g,i,j,beta=1):
    W=g['edges']
    if j<0:
        E=W[:]
        a,b,w=E[i]
        if w==1:E.pop(i)
        else:E[i]=[a,b,w-1]
    else:
        E=W+[[int(i),int(j),1]]
        if beta>1:E=[[u,v,w*beta] for u,v,w in W]+E[-1:]
    return dict(vertices=g['vertices'],edges=E)
class Explore:
    def __init__(self,p,b,seed=172):
        self.p=p;self.b=b
        self.n=b.n
        self.masks=np.array(masks(self.n),np.int32)[b.axis].copy()
        self.q=p.q[b.axis].astype(np.int32)
        self.rng=np.random.default_rng(seed)
        self.seen=set();self.collect=set();self.pool=[];self.pop=[];self.A=[]
        self.cnt=0
        self.base=len(b.Y)
    def go(self,g,depth,branch=6,scale=1):
        if g['vertices']>=60 or not len(self.p.N):return
        self.cnt+=1;n=self.n;b=self.b;p=self.p
        S,Z,dec=mark(n,g,self.masks)
        assert not S@self.q
        V=p.V[:,b.axis]
        if np.any(V@S):
            if p.include(clean(g,n)):p.show()
            if not len(p.N):return
            V=p.V[:,b.axis]
        bulk=Z[n+1:]
        key=hash(tuple(sorted(h.tobytes() for h in bulk)))
        if key in self.seen:return
        self.seen.add(key);m=len(Z);W=np.array(g['edges'],np.int32)
        new=[]
        for j,v in enumerate(bulk,n+1):
            if not v.any():continue
            h=v.tobytes()
            if h not in self.collect:
                self.collect.add(h)
                r=len(b.Y);idx=b.fromz(v,('G',g,j),m-n-1)
                if idx==r:new.append(idx)
        if new:self.pool.append(g)
        if m<=n+1:return
        I,J=np.tril_indices(m,-1)
        a=(I>n)
        I=I[a];J=J[a]
        plus=(Z[I]*Z[J]<0).astype(np.int8)
        F=np.vstack([plus,-dec])
        gap=F@self.q
        assert gap.min()>=0
        M=np.flatnonzero(gap==0)
        if not len(M):return
        def put(i,beta=1):
            return change(g,int(I[i]) if i<len(I) else int(i-len(I)),int(J[i]) if i<len(I) else -1,beta)
        rv=F[M]@V.T
        if rv.any():
            for j in pick(rv):
                h=put(M[j])
                z=clean(h,n)
                if p.include(z):
                    print('walk',self.cnt,len(self.seen),len(b.Y),len(new),p.time(),flush=True)
                    self.pool.append(z)
            p.show()
        if depth<=0 or not len(p.N):return
        # Prefer internal pairs and ties, with a uniform component.
        nr=np.flatnonzero(V.any(0))
        touches=(np.abs(F[M][:,nr])).sum(1)
        probs=1.0+np.sqrt(touches)+2*(M>=len(I))
        J0=np.minimum(M,len(I)-1)
        probs+=np.where((M<len(I))&(J[J0]>n),2.,0.)
        touched=0
        for e in self.rng.choice(M,size=min(len(M),branch),replace=False,p=probs/probs.sum()):
            h=put(e,2 if self.rng.integers(4)==0 else 1)
            if len(h['edges'])>90:continue
            self.go(h,depth-1,max(3,branch//2))
            if not len(p.N):return
    def run(self,examples,limit=190):
        t=self.p.time();last=len(self.b.Y)
        for j,g in enumerate(examples):
            if not len(self.p.N):return
            if self.p.time()-t>=limit:break
            self.go(g,1,4)
            self.pop.append(g)
            if j%50==0:print('initial',j,'moves',self.cnt,'graphs',len(self.seen),'states',len(self.b.Y),'time',self.p.time(),flush=True)
        if len(self.b.Y)<35000:self.b.test(last);last=len(self.b.Y)
        for j in range(5000):
            if not len(self.p.N):return
            if self.p.time()-t>limit:break
            H=self.pool if self.pool and self.rng.integers(5)>0 else self.pop
            g=H[self.rng.integers(len(H))]
            self.go(g,2,9) if j<0 else self.deep(g)
            if len(self.b.Y)>last+4600:
                self.b.test(last);last=len(self.b.Y)
            if j%50==0:print('deep',j,self.cnt,len(self.seen),len(self.b.Y),self.p.time(),flush=True)
            if len(self.b.Y)>48000:break
        if len(self.p.N):self.b.test(last)
    def deep(self,g):
        S,Z,dec=mark(self.n,g,self.masks)
        a,b=np.tril_indices(len(Z),-1)
        M=np.flatnonzero((a>self.n)&(((Z[a]*Z[b]<0)@self.q)==0))
        if not len(M):return
        i=self.rng.choice(M)
        self.go(change(g,int(a[i]),int(b[i]),2 if self.rng.integers(4)==0 else 1),2,6)
def run(seed=7,limit=220):
    p=get('V7p_star0:2','wf',['wj','sw','wd','wx'])
    if not len(p.N):p.finish();return
    b=prepare(p)
    roots=[clean(g,8) for g in p.G[::-1]+p.prior[::-1]]
    trial(roots[0]);trial(roots[1])
    e=Explore(p,b,seed)
    e.run(roots,limit)
    p.show();p.finish()
if __name__=='__main__':run(*map(int,sys.argv[1:]))
