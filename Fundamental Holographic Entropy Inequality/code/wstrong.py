from wjoin import *
import wjoin as old

stage=ct.CDLL(str(Path('tmp/joinstage.dll').resolve()))
class Strong(Builder):
    def __init__(self,p):
        super().__init__(p)
        Q=np.flatnonzero(p.q)
        W=np.flatnonzero((p.q==0)&p.V.any(0))
        assert len(Q)<=64 and len(W)<=64
        self.axis=np.r_[Q,W]
        self.r=len(Q)
        self.left=(1<<self.r)-1
        self.weights=np.array([bitvec(((p.q[Q]*a>0)&((abs(p.q[Q])&b)!=0))) for b in [1,2,4] for a in [1,-1]],np.uint64)
        self.cut=0
    def test(self,at=0):
        p=self.p
        if not len(p.N):return
        vals=np.asarray([(a&self.left,b&self.left) for a,b in self.Y],np.uint64)
        de=np.array([(a&((1<<64)-1),a>>64,b&((1<<64)-1),b>>64) for a,b in self.Y],np.uint64)
        print('compare',len(de),at,p.time(),flush=True)
        while len(p.V):
            N=ll(p.N)
            h=(np.array([self.rng.randrange(1,10000) for _ in N])@np.array([up(d) for d in N]))[self.axis]
            sub=np.nonzero(h)[0]
            assert len(sub)<=64
            # Compact the active perturbation to its own uint64.
            V=np.zeros_like(vals)
            for i,x in enumerate(sub):
                V|=((de[:,(x//64)::2]>>(int(x)%64))&1)<<i
            objective=hashes(h[sub])
            loc=np.zeros(2,np.int32)
            if len(sub)<=18 and at==0:
                patterns,I,c=np.unique(V,axis=0,return_inverse=True,return_counts=True)
                idx=np.argsort(I,kind='stable')
                tab=vals[idx].copy()
                offsets=np.r_[0,np.cumsum(c)].astype(np.int32)
                print('strips',len(patterns),p.time(),flush=True)
                rc=stage.strips(len(patterns),0,pt(offsets),pt(patterns),pt(tab),pt(self.weights),pt(objective),pt(loc))
                loc=idx[loc]
            else:
                rc=stage.step(len(vals),at,pt(V),pt(vals),pt(self.weights),pt(objective),pt(loc))
            if not rc:break
            assert rc==1
            i,j=map(int,loc)
            g,x=rooted(self.n,self.T[i]);z,y=rooted(self.n,self.T[j])
            w=link(self.n,g,z,x,y)
            print('link',i,j,self.K[i],self.K[j],'size',w['vertices'],p.time(),flush=True)
            r=flowcut(w,self.n)
            assert not (r@p.q) and (r@p.V.T).any()
            if w['vertices']<120:w=clean(w,self.n)
            assert p.include(w)
        print('done',len(de),p.time(),flush=True)
    def combine(self,i,j,mode):
        a,b=self.Y[i];c,d=self.Y[j]
        e=(a&d)|(b&c)
        if e and sum(sign*(e&mask).bit_count() for sign,mask in old.buckets):return
        if mode==0:self.insert((a|c)&~e,(b|d)&~e,(self.T[i],self.T[j]),self.K[i]+self.K[j]+1)
        elif mode==1:self.insert(a|(c&~b),b|(d&~a),('P',self.T[i],self.T[j]),self.K[i]+self.K[j]+1)
    def extra(self,sz=14,base=6800,cap=120000):
        start=len(self.Y)
        ids=[i for i,k in enumerate(self.K) if k<=sz]
        ids.sort(key=lambda k:self.K[k])
        for i in ids:
            for j in ids[:base]:
                if i==j:break
                self.combine(i,j,0);self.combine(i,j,1);self.combine(j,i,1)
            if len(self.Y)>=cap:break
        if len(self.Y)>start:self.test(start)
def get(t,working,extras):
    p=Manager(t)
    p.file=Path('tmp/work_'+working+'_'+p.name+'.jsonl')
    for x in extras+[working]:
        f=Path('tmp/work_'+x+'_'+p.name+'.jsonl')
        if f.exists():
            for s in f.read_text().splitlines():p.include(json.loads(s),False)
    print('actual',126+len(p.R),p.time(),flush=True)
    p.show()
    return p
def prepare(p):
    b=Strong(p);old.buckets=[]
    for sign in (1,-1):
        for x in range(1,int(abs(p.q).max())+1):
            old.buckets.append((sign,bitvec(sign*p.q[b.axis]>=x)))
    return b
def main(t):
    p=get(t,'sw',['wd','wj'])
    b=prepare(p)
    pack=b.init();b.even(*pack,limit=150000)
    if len(p.N):b.extra(sz=12,base=1100,cap=140000)
    if len(p.N):b.grow(185000,42)
    p.show();p.finish()
if __name__=='__main__':main('V7p_star0:2')
