"""Sparse constructive search with a separately verified output."""
from hsearch import *
import scipy.sparse as sp
from collections import Counter
library=ct.CDLL(str(Path('tmp/sparsebox.dll').resolve()))
def output_graph(Y):
    n,m=Y.shape
    # An injective hash on this set. Each edge is also checked on the rows.
    d=np.random.default_rng(2112).integers(1,2**64-1,m,dtype=np.uint64)
    code=Y.astype(np.uint64)@d
    order=code.argsort()
    seq=code[order]
    assert (seq[:-1]<seq[1:]).all()
    I=[];J=[]
    for k in range(m):
        high=np.flatnonzero(Y[:,k])
        query=code[high]-d[k]
        lo=seq.searchsorted(query).clip(0,n-1)
        ok=(seq[lo]==query)
        i=high[ok].astype(np.int32);j=order[lo[ok]].astype(np.int32)
        t=Y[i];t[:,k]-=1
        assert np.array_equal(t,Y[j])
        I.append(i);J.append(j)
    i=np.concatenate(I);j=np.concatenate(J)
    A=sp.coo_matrix((np.ones(len(i),np.uint8),(i,j)),shape=(n,n)).tocsr()
    A=(A+A.T).tocsr()
    return A.indptr.astype(np.int32),A.indices.astype(np.int32)
    
def prefix(R,Y):
    w=sum(b for m,b in R)
    assert w<=128
    z=np.zeros((len(Y),128),np.uint8)
    j=0
    for i,(m,b) in enumerate(R):
        z[:,j:j+b]=Y[:,i,None]>np.arange(b)
        j+=b
    return np.packbits(z,axis=1,bitorder='little').view(np.uint64).copy()

class Big:
    def __init__(self,tag='V7p_corner:12',K=320,k=2):
        self.tag=tag;self.name='big_'+tag.replace(':','_')
        self.t=time.monotonic();self.k=k
        self.v=load(tag);n,L,R=terms(self.v,k)
        self.L=L;self.R=R;self.K=K
        assert n==8 and k==2
        self.steps=[a for m,a in L]
        self.groups=[0]*len(L)
        X,E=box(L,self.steps,self.groups)
        self.X=X;self.E=E
        print('input',X.shape,E.shape,self.now(),flush=True)
        Y0=output_labels(R,700000)
        self.nall=len(Y0)
        self.idx=np.flatnonzero(Y0.sum(1)%2==0).astype(np.int32)
        self.Y=Y=Y0[self.idx].copy()
        self.rev=np.full(self.nall,-1,np.int32);self.rev[self.idx]=np.arange(len(Y))
        self.P=prefix(R,Y)
        self.N=N=len(X);self.m=m=len(Y)
        print('outputs',Y.shape,'max K',K,'GB',round(K*N*4/1e9,2),self.now(),flush=True)
        self.yoff,self.ystep=output_graph(Y0)
        print('output edges',len(self.ystep)//2,self.now(),flush=True)
        dx=costs(8,L,X);dy=costs(8,R,Y)
        assert min(dx.min(),dy.min())>=0 and max(dx.max(),dy.max())<128
        self.dx=dx.astype(np.uint8);self.dy=dy.astype(np.uint8)
        self.stride=int(dx.max())+1
        self.A=A=np.zeros((9,self.stride,(m+63)//64),np.uint64)
        for j,p in enumerate(dy.T):
            for k in range(self.stride):
                a=np.packbits(p<=k,bitorder='little')
                A[j,k].view('u1')[:len(a)]=a
        self.C=np.empty(N,np.int32)
        self.D=np.empty((N,K),np.int32)
        assert all(a.flags.c_contiguous for a in [X,E,self.P,self.idx,self.rev,self.yoff,self.ystep,A,self.dx,self.dy])
        r=library.pin_counts(N,m,K,self.stride,ptr(A),ptr(self.dx),ptr(self.C),ptr(self.D))
        print('pins',r,self.C.min(),self.C.max(),self.C.sum(),(self.C<=K).sum(),self.now(),flush=True)
        assert not r
        assert self.C.min()>=1
        for i in np.random.default_rng(1717).choice(N,200):
            row=np.flatnonzero((self.dx[i]>=self.dy).all(1))
            assert self.C[i]==len(row)
            if len(row)<=K:assert np.array_equal(row,self.D[i,:len(row)])
    def now(self):return round(time.monotonic()-self.t,3)
    def force(self,cap=18,seed=313,mode=-1):
        N=self.N;K=self.K
        if mode<0:
            C=self.C;D=self.D
            trace=np.empty((max(2000,N*12),2),np.int32)
            order=np.argsort(C,kind='stable').astype(np.int32)
        else:
            C=self.C.copy();D=self.D.copy()
            trace=np.empty((0,2),np.int32)
            order=np.argsort(C+np.random.default_rng(seed).random(N)).astype(np.int32)
        Z=np.empty(N,np.int32);stats=np.zeros(10,np.int32)
        r=library.force(N,self.m,K,self.stride,ptr(self.A),ptr(self.dx),ptr(self.dy),len(self.E),ptr(self.E),ptr(C),ptr(D),ptr(self.P),ptr(self.idx),ptr(self.rev),self.nall,ptr(self.yoff),ptr(self.ystep),ptr(order),cap,mode,seed,ptr(Z),ptr(trace) if len(trace) else None,len(trace),ptr(stats))
        print('force',mode,r,stats[:4].tolist(),C.sum(),(C==1).sum(),(C<=K).sum(),self.now(),flush=True)
        assert r>=0
        if mode<0 and r:
            if stats[2]>=len(trace):print('trace overflow',flush=True);return False
            live={r-1}
            for i,j in trace[:stats[2]][::-1]:
                if int(i) in live:live.add(int(j))
            out=dict(vector=self.v,k=self.k,mode='real',core=self.X[sorted(live)].tolist())
            print('first failure',r,len(live),self.now(),flush=True)
            Path('tmp/core_'+self.name+'_real_par.json').write_text(json.dumps(out))
            return False
        if mode<0:return True
        assert (Z<self.m).all() and (Z>=-1).all()
        self.quality(Z)
        return Z
    def quality(self,Z):
        bad=0
        for a in range(0,len(self.E),50000):
            i,j,w=self.E[a:a+50000].T
            bad+=int(np.count_nonzero((Z[i]>=0)&(Z[j]>=0)&(np.bitwise_count(self.P[Z[i]]^self.P[Z[j]]).sum(1)>w)))
        print('quality',bad,'unassigned',int((Z<0).sum()),'time',self.now(),flush=True)
        return bad
    def save(self,Z):
        assert (Z>=0).all() and not self.quality(Z)
        tag='lift_'+self.tag.replace(':','_')
        np.savez(f'tmp/grid_{tag}.npz',X=self.X,Z=self.Y[Z],k=self.k,q=self.v,steps=self.steps,groups=self.groups)
        save(self.v,tag)

def run(tag,K=300):
    a=Big(tag,K)
    if not a.force():return
    for j in range(2):
        Z=a.force(7,313+j*311,j)
        np.save('tmp/'+a.name+'_base'+str(j)+'.npy',Z)
        if (Z>=0).all() and not a.quality(Z):a.save(Z);break
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
