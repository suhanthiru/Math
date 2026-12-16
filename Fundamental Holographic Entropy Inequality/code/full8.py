"""Larger-domain tests for a known valid lift. Only positive certificates count."""
from hugewave import *
from labels import costs
import gc
sys.path.insert(0,'.')
import verify_t8 as central
def masks(L,G):
    y=np.zeros(1,np.int32)
    for j,(S,w) in enumerate(L):
        need=sum(1<<i for i,(T,b) in enumerate(L[:j]) if T&~S==0 and G[i]==G[j])
        ban=sum(1<<i for i,(T,b) in enumerate(L[:j]) if T&S==0 and G[i]==G[j])
        y=np.r_[y[y&need==0],y[y&ban==0]|(1<<j)]
    return y
def edges(y,steps):
    # Temporary direct index avoids large repeated binary searches.
    table=np.full(1<<len(steps),-1,np.int32)
    table[y]=np.arange(len(y),dtype=np.int32)
    counts=[]
    for i,w in enumerate(steps):
        counts.append(np.count_nonzero((y&(1<<i)!=0)&(table[y^(1<<i)]>=0)))
    E=np.empty((sum(counts),3),np.int32);at=0
    for i,w in enumerate(steps):
        l=table[y^(1<<i)]
        ok=(y&(1<<i)!=0)&(l>=0)
        j=at+counts[i]
        E[at:j,0]=np.flatnonzero(ok)
        E[at:j,1]=l[ok]
        E[at:j,2]=w
        at=j
    return E
def pack(y):
    return (y>0)@(1<<np.arange(y.shape[1],dtype=np.int32))
class Full(Solve):
    def __init__(self,K=28,tag='T8',cache='tmp/short_V7p_corner_12_48_11.npz',variant=0):
        self.t=time.monotonic();self.tag=tag
        self.name=tag+'_full';self.K=K;self.k=2
        self.v=json.loads(Path(f'records/{tag}.json').read_text())
        _,self.L,self.R=terms(self.v,2)
        self.variant=variant
        self.steps=[b for X,b in self.L]
        if variant:
            split={1:['CEG','DEFG','ABDFH'],2:['ADE','CEG','DEFG','ABDFH'],3:['CEG','DEFG','ABDFH','BCEFG'],4:['CEG','DEFG','ABDFH','BCDFG'],5:['CEG','DEFG'],6:['ADE','CEG','DEFG'],7:['CEG','DEFG','ABDFH','BEFH']}[variant]
            self.name=tag+'_mix'+str(variant)
            self.steps=[2 if x in split else b for (x,w),b in zip(central.L,self.steps)]
        self.groups=self.steps[:]
        if variant:self.keys=self.mixed()
        else:self.keys=masks(self.L,self.groups)
        self.N=len(self.keys)
        assert np.all(self.keys[1:]>self.keys[:-1])
        self.cache=cache
        self.pfile=f'tmp/pins_{tag}_equal_{K}.npz' if not variant else f'tmp/pins_{self.name}_{K}.npz'
        print('inputs',self.N,self.now(),flush=True)
        with np.load(cache) as f:
            for a in ['Y','rev','P','dy','idx','yoff','ystep']:setattr(self,a,f[a])
        self.m=len(self.Y);self.nall=len(self.rev)
        self.dx=np.empty((self.N,9),np.uint8)
        bits=1<<np.arange(len(self.L),dtype=np.int32)
        for x in range(0,self.N,60000):
            if variant:
                arr=self.coords(self.keys[x:x+60000])
            else:arr=((self.keys[x:x+60000,None]&bits)!=0)*np.array(self.steps,np.uint8)
            h=costs(8,self.L,arr)
            assert h.min()>=0 and h.max()<128
            self.dx[x:x+60000]=h
        self.stride=int(self.dx.max())+1
        self.A=np.zeros((9,self.stride,(self.m+63)//64),np.uint64)
        for j,p in enumerate(self.dy.T):
            for k in range(self.stride):
                a=np.packbits(p<=k,bitorder='little')
                self.A[j,k].view('u1')[:len(a)]=a
        print('dx',self.stride,self.now(),flush=True)
        self.reset()
        self.E=self.mixededges() if variant else edges(self.keys,self.steps)
        print('edges',len(self.E),self.now(),flush=True)
    def mixed(self):
        w=np.zeros(1,np.int64)
        bits=np.zeros(1,np.int32)
        base=1;stride=[];radix=[]
        for j,(S,b) in enumerate(self.L):
            st=self.steps[j];a=b//st
            stride.append(base);radix.append(a+1)
            need=sum(1<<i for i,(T,w0) in enumerate(self.L[:j]) if T&~S==0 and self.steps[i]==st)
            ban=sum(1<<i for i,(T,w0) in enumerate(self.L[:j]) if T&S==0 and self.steps[i]==st)
            V=[];M=[]
            for t in range(a+1):
                ok=bits&((need if t<a else 0)|(ban if t else 0))==0
                V.append(w[ok]+t*base)
                M.append(bits[ok]|((1<<j) if t else 0))
            w=np.concatenate(V);bits=np.concatenate(M);base*=a+1
        self.strides=np.array(stride,np.int64)
        self.radices=np.array(radix,np.int64)
        return w
    def coords(self,u):
        return ((u[:,None]//self.strides%self.radices)*np.array(self.steps)).astype(np.uint8)
    def mixededges(self):
        # A compressed inverse dictionary indexed by 64-word blocks.
        y=self.keys
        assert y.max()<2**31
        size=int(y.max()//64+1)
        flags=np.zeros(size,np.uint64)
        np.bitwise_or.at(flags,y//64,np.uint64(1)<<(y.astype(np.uint64)%64))
        before=np.cumsum(np.r_[0,np.bitwise_count(flags)[:-1]],dtype=np.int32)
        def lookup(z):
            a=z//64
            b=np.uint64(1)<<(z.astype(np.uint64)%64)
            found=flags[a]
            good=(found&b)!=0
            return good,before[a[good]]+np.bitwise_count(found[good]&(b[good]-1))
        E=[]
        for u,r,d in zip(self.strides,self.radices,self.steps):
            idx=np.flatnonzero(y//u%r!=0)
            ok,src=lookup(y[idx]-u)
            e=np.empty((len(src),3),np.int32)
            e[:,0]=idx[ok];e[:,1]=src;e[:,2]=d
            assert (y[e[:,0]]-y[e[:,1]]==u).all()
            E.append(e)
        return np.concatenate(E)
    def reset(self):
        if Path(self.pfile).exists():
            self.C=self.D=None
            with np.load(self.pfile) as f:self.C=f['C'];self.D=f['D']
            print('loaded pins',self.now(),flush=True)
            return
        self.C=np.empty(self.N,np.int32);self.D=np.zeros((self.N,self.K),np.int32)
        for start in range(0,self.N,400000):
            m=min(self.N-start,400000)
            r=libh.pin_counts(m,self.m,self.K,self.stride,ptr(self.A),ptr(self.dx[start:]),ptr(self.C[start:]),ptr(self.D[start:]))
            assert not r
            if not start%1200000:print('pinned',start,m,self.now(),flush=True)
        print('pin sizes',self.C.min(),self.C.max(),np.count_nonzero(self.C<=self.K),self.now(),flush=True)
        assert self.C.min()>=1
        np.savez(self.pfile,C=self.C,D=self.D)
    def hint(self):
        with np.load(self.cache) as f:
            if self.variant:old=(f['X']//np.array(self.steps))@self.strides
            else:old=pack(f['X'])
        i=np.searchsorted(self.keys,old)
        assert np.array_equal(self.keys[i],old)
        with gzip.open('certificates/'+self.tag+'.bits.gz','rb') as f:
            meta=json.loads(f.readline())
            raw=f.read()
        n=len(i)
        b=np.frombuffer(raw,np.uint8).reshape(n,-1)
        h=np.zeros((n,16),np.uint8)
        h[:,:b.shape[1]]=b
        z=h.view(np.uint64)
        rng=np.random.default_rng(3536)
        D=rng.integers(10,2**64-1,2,dtype=np.uint64)
        code=self.P@D;order=code.argsort()
        idx=order[code[order].searchsorted(z@D)]
        assert np.array_equal(z,self.P[idx])
        sol=np.full(self.N,-1,np.int32)
        sol[i]=idx
        return sol
    def attempt(self,seed,mode,cap,effort,skip,prior,name):
        C=self.C;D=self.D;N=self.N
        Z=np.empty(N,np.int32);stats=np.zeros(8,np.int32)
        H=None
        if prior:
            H=self.hint()
            if prior==2:
                yes=H>=0;C[yes]=1;D[yes,0]=H[yes]
        order=np.argsort(C+np.random.default_rng(seed).random(N)).astype(np.int32)
        print('start',prior,'single',np.count_nonzero(C==1),self.now(),flush=True)
        r=libh.attempt(N,self.m,self.K,self.stride,ptr(self.A),ptr(self.dx),ptr(self.dy),len(self.E),ptr(self.E),ptr(C),ptr(D),ptr(self.P),ptr(self.idx),ptr(self.rev),self.nall,ptr(self.yoff),ptr(self.ystep),ptr(order),cap,mode,seed,ptr(Z),ptr(H) if H is not None else None,500,effort,skip,ptr(stats))
        print('attempt',seed,mode,cap,effort,skip,'r',r,'stats',stats[:4].tolist(),self.now(),flush=True)
        if r:return None
        assert (Z>=-1).all() and (Z<self.m).all()
        np.save('tmp/'+name+'.npy',Z)
        return Z
    def quality(self,Z):
        n=0
        for j in range(0,len(self.E),90000):
            a,b,d=self.E[j:j+90000].T
            r=np.bitwise_count(self.P[Z[a]]^self.P[Z[b]])
            n+=np.count_nonzero((r[:,0]+r[:,1]>d)&(Z[a]>=0)&(Z[b]>=0))
        print('bad',n,'missing',np.count_nonzero(Z<0),self.now(),flush=True)
        return n
    def done(self,Z):
        assert Z.min()>=0 and not self.quality(Z)
        width=(sum(b for S,b in self.R)+7)//8
        meta=dict(vector=self.v,k=2,steps=self.steps,groups=self.groups,format='bits-le')
        path='tmp/'+self.name+'.bits.gz'
        with gzip.GzipFile(path,'wb',compresslevel=7,mtime=0) as f:
            f.write(json.dumps(meta).encode()+b'\n')
            for i in range(0,len(Z),32000):
                f.write(self.P[Z[i:i+32000]].view('u1')[:,:width].tobytes())
        print('EXTRACTED',path,self.now(),flush=True)
def main(K=28,seed=935,mode=0,cap=18,effort=3,skip=0,prior=2,dur=45,variant=0):
    a=Full(K,variant=variant);bigwalk.walk=libh
    while prior>=0:
        name=f'full_{a.tag}_{K}_{seed}_{mode}_{cap}_{effort}_{skip}_{prior}'
        if variant:name=f'mix{variant}_'+name
        if Path('tmp/'+name+'.npy').exists():
            Z=np.load('tmp/'+name+'.npy')
        else:
            Z=a.attempt(seed,mode,cap,effort,skip,prior,name)
            a.reset()
        if Z is not None:break
        prior-=1
    if Z is None:return
    if Z.min()>=0 and not a.quality(Z):a.done(Z);return
    if not dur:return
    best=1000000
    for m in [1,0,1,3,0,1]:
        Z,r=a.improve(Z,seed=seed+21,mode=m,seconds=dur)
        if not r:a.done(Z);return
        if r<best:best=r;np.save('tmp/'+name+'_best.npy',Z)
        elif r>max(best*3,500):break
        seed+=1911
    print('finished',name,best,a.now(),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
