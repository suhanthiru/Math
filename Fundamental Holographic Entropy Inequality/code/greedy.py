"""Try AC-preserving decisions. No proof of impossibility is inferred."""
from parity import *
from verify import verify
from encode import dist
import gzip

dll=ct.CDLL(str(Path('tmp/greedy.dll' if os.name=='nt' else 'tmp/greedy.so').resolve()))

class Task:
    def __init__(self,row,mode='real',prefix='par',v=None):
        self.row,self.mode=row,mode
        data=Path('tmp')/f'{prefix}_{row}_{mode}.npz'
        self.v=getvec(row,mode) if v is None else v
        self.n,self.L,self.R=terms(self.v)
        with np.load(data) as g:
            self.X,self.Y,self.E,self.S,self.C,self.D,cap=[g[k] for k in ('X','Y','E','S','C','D','cap')]
        assert self.C.max()<=cap and self.C.min()>0 and self.X.shape[0]==len(self.C)
        self.P=packed(self.R,self.Y)
        self.N=len(self.X)
        self.gap,self.near=None,None
        self.pref=None
        self.glob=np.bincount(self.D,minlength=len(self.Y)).astype(np.int32)
        self.rstart=self.rnei=None
        if np.max(self.E[:,2])==1:
            adj=[[] for _ in self.Y]
            for i in range(len(adj)):adj[i].append(i)
            for q in grid_edges(self.Y,self.R,'unit'):
                for a,b,d in q.tolist():
                    adj[a].append(b);adj[b].append(a)
            self.rstart=np.cumsum([0]+list(map(len,adj)),dtype=np.int32)
            self.rnei=np.array([i for a in adj for i in a],np.int32)
        self.out=np.zeros(self.N,np.int32)
        self.acc=None

    def order(self,strategy,seed):
        if self.gap is None:
            d=costs(self.n,self.L,self.X)
            self.gap=np.full(self.N,100000)
            self.near=d.min(axis=1)
            px=pins(self.n,self.L)
            for i,j in it.combinations(range(self.n+1),2):
                self.gap=np.minimum(self.gap,(d[:,i]+d[:,j]-dist(px[i],px[j]))//2)
        rng=np.random.default_rng(seed)
        rand=rng.random(self.N)
        if strategy==0: cost=self.C+rand
        elif strategy==1: cost=1000*self.gap+self.C+rand
        elif strategy==2: cost=1000*self.gap+10*self.near+self.C+rand
        elif strategy==3: cost=20*self.near+self.C+rand
        elif strategy==4: cost=self.C*(1+rand)+self.gap
        elif strategy==5: cost=rand
        elif strategy==6: cost=self.near+rand
        elif strategy==7: cost=-self.gap+rand
        elif strategy==8: cost=self.C*2+self.near+self.gap+rand
        else:raise ValueError()
        return np.argsort(cost).astype(np.int32)

    def run(self,strategy=0,heur=1,seed=0,budget=10000,seconds=60,order=None):
        t=time.monotonic()
        if order is None:order=self.order(strategy,seed)
        N=len(self.X)
        stats=np.zeros(10,np.int32)
        maxlog=min(16000000,len(self.D)+10)
        def ip(a):return ptr(a) if a is not None else None
        rc=dll.search(N,len(self.Y),len(self.E),ptr(self.E),ptr(self.P),ptr(self.S),ptr(self.C),ptr(self.D),
                 ptr(order),ip(self.pref),ip(self.glob),ip(self.rstart),ip(self.rnei),ptr(self.out),
                 heur,seed,budget,maxlog,seconds,ptr(stats))
        print(self.row,'strategy',strategy,heur,seed, 'code',rc,'assigned',int((self.out>=0).sum()),
              'of',N,'first/high/maxdepth/depth/fail/rem/init/log/scan/kvis',stats.tolist(),round(time.monotonic()-t,2),'s',flush=True)
        if rc==0:
            self.save()
            return True
        return False

    def save(self):
        name=f'greedy_{self.row}_{self.mode}'
        assert (self.out>=0).all()
        Z=self.Y[self.out]
        for i in range(0,len(self.E),20000):
            e=self.E[i:i+20000]
            assert (np.abs(Z[e[:,0]].astype(np.int32)-Z[e[:,1]]).sum(axis=1)<=e[:,2]).all()
        np.savez(f'tmp/{name}.npz',X=self.X,Z=Z)
        cert=dict(n=self.n,vector=self.v,k=1,mode=self.mode,reduced=False)
        if self.N<=100000:
            cert['table']=list(zip(self.X.tolist(),Z.tolist()))
            print('independent check',verify(cert),flush=True)
            Path(f'certificates/{name}.json.gz').write_bytes(gzip.compress(json.dumps(cert,separators=(',',':')).encode(),mtime=0))
        else:
            dest=Path(f'certificates/{name}.bin.gz')
            full=np.hstack((self.X,Z)).astype(np.uint8)
            with gzip.open(dest,'wb',compresslevel=6) as f:
                f.write(json.dumps(cert).encode()+b'\n')
                f.write(full.tobytes())

def run(rows,mode,seconds=40,budget=4000,tries=3,prefix='par'):
    for row in rows:
        job=Task(row,mode,prefix)
        for seed,(strategy,heur) in enumerate([(0,1),(1,1),(4,9),(8,13),(3,1),(0,5),(2,9),(6,5),(1,0)][:tries]):
            if job.run(strategy,heur,seed,budget,seconds):break
        del job
if __name__=='__main__':
    run(sys.argv[3:],sys.argv[1],tries=int(sys.argv[2]))
