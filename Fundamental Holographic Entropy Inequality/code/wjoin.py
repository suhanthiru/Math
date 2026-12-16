from wrank import *
from rootcut import link
from signals import bitvec
from fastmed import pt
import ctypes as ct,random

lib=ct.CDLL(str(Path('tmp/wjoin.dll').resolve()))
def hashes(x):
    b=np.unpackbits(np.arange(256,dtype=np.uint8)[:,None],bitorder='little',axis=1)
    return np.pad(x.astype(np.int32),(0,128-len(x))).reshape(16,8)@b.T

def rooted(n,t):
    c=n+1;E=[]
    def step(t,cap=1):
        nonlocal c
        if type(t)==int:return t
        if t[0]=='G':
            _,g,r=t
            a=c-n-1
            c+=g['vertices']-n-1
            def ren(i):return i if i<=n else i+a
            for i,j,w in g['edges']:E.append([ren(i),ren(j),cap*w])
            return ren(r)
        v=c;c+=1
        if t[0]=='P':
            E.extend([[v,step(t[1],2*cap),2*cap],[v,step(t[2],cap),cap]])
        else:
            for s in t:E.append([v,step(s,cap),cap])
        return v
    x=step(t)
    return dict(vertices=c,edges=E),x

class Builder:
    def __init__(self,p,n=8):
        self.p=p;self.n=n
        self.axis=np.flatnonzero((p.q!=0)|p.V.any(0))
        self.m=len(self.axis)
        assert self.m<=128
        self.A={};self.Y=[];self.T=[];self.K=[]
        self.q=hashes(p.q[self.axis]);self.rng=random.Random(17)
        self.mask=(1<<self.m)-1
    def insert(self,a,b,t,k):
        key=(a,b)
        j=self.A.setdefault(key,len(self.T))
        if j==len(self.T):self.T.append(t);self.K.append(k);self.Y.append(key)
        elif k<self.K[j]:self.T[j]=t;self.K[j]=k
        return j
    def fromz(self,z,t,k):return self.insert(bitvec(z>0),bitvec(z<0),t,k)
    def test(self,at=0):
        X=np.array([(a&((1<<64)-1),b&((1<<64)-1),a>>64,b>>64) for a,b in self.Y],np.uint64)
        p=self.p
        print('check',len(X),at,p.time(),flush=True)
        while len(p.V):
            N=ll(p.N)
            h=hashes((np.array([self.rng.randrange(1,10000) for _ in N])@np.array([up(d) for d in N]))[self.axis])
            loc=np.zeros(2,np.int32)
            rc=lib.hit(len(X),at,pt(X),pt(self.q),pt(h),pt(loc))
            if rc==0:break
            assert rc==1,loc
            i,j=map(int,loc)
            g,x=rooted(self.n,self.T[i]);z,y=rooted(self.n,self.T[j])
            w=link(self.n,g,z,x,y)
            print('link',i,j,self.K[i],self.K[j],'size',w['vertices'],p.time(),flush=True)
            r=flowcut(w,self.n)
            assert not (r@p.q) and (r@p.V.T).any()
            if w['vertices']<120:w=clean(w,self.n)
            assert p.include(w)
            at=i
        print('done',len(X),p.time(),flush=True)
    def init(self):
        p=self.p;n=self.n
        rc,(m,P,T)=fast(p.q.tolist())
        assert rc
        pin=M(n).T[:,self.axis]
        F=[];Y=[];K=[]
        for i,t in enumerate(T):
            if t is None:a=bitvec(pin[i]);z=i;k=0
            else:
                a,b,c=[F[j] for j in t]
                a=(a&b)|(b&c)|(a&c)
                z=tuple(Y[j] for j in t);k=1+sum(K[j] for j in t)
            self.insert(a,self.mask^a,z,k)
            F.append(a);Y.append(z);K.append(k)
        self.m0=len(self.Y)
        print('forced',self.m0,p.time(),flush=True)
        W,S=starset(n,3,16)
        I=np.flatnonzero(S@p.q==0)
        Z=W[I]@(2*pin-1)
        for i,z in zip(I,Z):
            self.fromz(z,('G',graphstar(n,W[i]),n+1),1)
        print('stars',len(self.Y),p.time(),flush=True)
        for g in p.G+p.prior:
            Z,s=states(g,n)
            assert not np.dot(s,p.q)
            for j,z in enumerate(Z[n+1:,self.axis]):self.fromz(z,('G',g,n+1+j),g['vertices']-n-1)
        print('graphs',len(self.Y),p.time(),flush=True)
        self.test()
        return P,F,Y,K
    def even(self,P,F,Y,K,limit=50000):
        m=len(self.Y)
        reps=sorted(range(len(P)),key=lambda i:K[i])
        count=0
        for i in reps:
            a,b=P[i]
            for j in reps:
                if i==j:break
                x,y=P[j]
                if (x^a).bit_count()!=(y^b).bit_count():continue
                if K[i]+K[j]>50:continue
                self.insert(F[i]&F[j],self.mask^(F[i]|F[j]),(Y[i],Y[j]),K[i]+K[j]+1);count+=1
            if len(self.Y)>=limit:break
        print('even',len(self.Y),count,self.p.time(),flush=True)
        self.test(m)
    def grow(self,limit=80000,seed=14):
        m=len(self.Y);n=self.n
        rng=random.Random(seed)
        q=self.p.q[self.axis]
        for step in range(limit*25):
            i=rng.randrange(len(self.Y))
            j=rng.randrange(self.m0 if step%4==0 else len(self.Y))
            if self.K[i]+self.K[j]>74:continue
            a,b=self.Y[i];c,d=self.Y[j]
            e=(a&d)|(b&c)
            if e and sum((1 if work>0 else -1)*(e&mask).bit_count() for work,mask in buckets):continue
            if step%3:
                self.insert(a|(c&~b),b|(d&~a),('P',self.T[i],self.T[j]),self.K[i]+self.K[j]+1)
            else:self.insert((a|c)&~e,(b|d)&~e,(self.T[i],self.T[j]),self.K[i]+self.K[j]+1)
            if len(self.Y)>=limit:break
        self.test(m)
def run(tag):
    global buckets
    p=Manager(tag)
    p.file=Path('tmp/work_wj_'+p.name+'.jsonl')
    if p.file.exists():
        for s in p.file.read_text().splitlines():p.include(json.loads(s),False)
    if not len(p.N):p.finish();return
    b=Builder(p)
    buckets=[]
    for sign in (1,-1):
        for x in range(1,int(abs(p.q).max())+1):
            buckets.append((sign,bitvec(sign*p.q[b.axis]>=x)))
    pack=b.init();b.even(*pack,limit=38000)
    if len(p.N):b.grow(72000)
    p.show();p.finish()
if __name__=='__main__':run(sys.argv[1])
