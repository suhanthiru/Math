"""Find tight graphs from approximate candidates by recosting cut partitions.
The LP is only a generator. All resulting graphs are verified from scratch."""
from wstrong import get
from wrank import *
from facewalk import mark
from tightlp import network
from itertools import combinations
class Repair:
    def __init__(self,p):
        self.p=p
        self.q=p.q;self.n=8
        self.left=np.flatnonzero(p.q>0)
        self.right=np.flatnonzero(p.q<0)
        self.x0=M(self.n).T.astype(np.int16)
        self.ms=np.array(masks(self.n),np.int32)
        O=np.load(f'tmp/grid_lift_{p.name}.npz')
        assert np.all(O['q']==self.q)
        self.ids={bytes(x):k for k,x in enumerate((O['X']>0).astype(np.uint8))}
        self.Z=O['Z'].astype(np.int16)
        self.nterm=9
        self.D=np.stack([up(d) for d in ll(p.N)])
        self.seed=np.random.default_rng(87)
    def labels(self,g):
        if g['vertices']<63 and max(w for i,j,w in g['edges'])<1e6:
            S,A,D=mark(self.n,g,self.ms)
        else:A,S=states(g,self.n)
        assert (self.x0==(A[:self.nterm]>0)).all()
        return A,S
    def reduction(self,X,d,limit=None):
        q=self.q;T=self.nterm
        A=self.left;B=self.right
        C=np.flatnonzero((q==0)&(d<0))
        D=np.flatnonzero((q==0)&(d>0))
        U=np.r_[A,C]
        # Each negative extra term of d only needs one chosen upper cut.
        J=np.unique(X[:,U],axis=0,return_index=True)[1]
        J.sort()
        X=X[J]
        assert np.all(X[:T]==self.x0)
        try:ids=[self.ids[bytes(r)] for r in X[:,A].astype(np.uint8)]
        except KeyError:return
        Y=self.Z[ids]
        N=len(X)
        i,j=np.tril_indices(N,k=-1)
        s=i>=T
        i=i[s];j=j[s]
        diff=Y[i]-Y[j]; xx=X[i]-X[j]
        lhs=np.abs(xx[:,A])@q[A]*2
        gap=lhs-np.abs(diff).sum(1)
        assert not (gap<0).any()
        take=gap==0
        if limit:take&=(lhs<=limit)|(j<T)
        i=i[take];j=j[take];diff=diff[take];xx=xx[take]
        if not len(i):return
        cost=(np.abs(xx[:,U])@d[U]).astype(float)+np.abs(diff)@(d[B]/(-2*q[B]))
        fixed=np.zeros((len(i),len(B)+len(D)),np.int8)
        fixed[:,:len(B)]=np.sign(diff)
        pos=np.zeros((N,len(B)+len(D)),np.int32)
        pos[:T,len(B):]=self.x0[:,D]*d[D]
        return self.n,N,i,j,np.arange(T),cost,fixed,pos
    def tryit(self,X,d,limit=5,edges=None,tag=''):
        z=self.reduction(X,d,limit=edges)
        if not z:return
        if z[1]<=9:return
        r,h=network(z,limit=limit)
        if h is None:
            if r.status:print(tag,'LP',z[1],len(z[2]),r.status,self.p.time(),flush=True)
            return
        e=flowcut(h,8)
        print(tag,'solution',z[1],len(z[2]),r.fun,'g',h['vertices'],len(h['edges']),'gap',e@self.q,'d',e@d,self.p.time(),flush=True)
        if e@self.q or e@d<=0:return
        H=clean(h,8)
        if self.p.include(H):
            self.p.show()
            return H
    def sample(self,X,k):
        if k==0:return (X>0).astype(np.int16)
        if k==1:
            A=(X>=0).astype(np.int16);A[:self.nterm]=self.x0
            # A maximal minimum cut need not satisfy disjointness. Only fill
            # ties in coordinates off the normal.
            A[:,self.left]=X[:,self.left]>0
            return A
        Z=X==0
        F=(X>0).astype(np.int16)
        M=Z&(self.q[None,:]==0)
        F[M]=self.seed.integers(0,2,size=M.sum())
        return F
    def process(self,file,limit=3,tries=2):
        obj=json.loads(file.read_text())
        g=obj['graph'];A,S=self.labels(g)
        if not np.all(S==obj['entropy']):return
        law=np.abs(self.D@S)
        print(file.stem,'base',S@self.q,'D',self.D@S,'sec',self.p.time(),flush=True)
        for i in np.argsort(-law):
            if not law[i]:continue
            a=self.D[i]*np.sign(self.D[i]@S)
            for k in range(tries):
                if (np.asarray(self.p.R)@a).any():break
                self.tryit(self.sample(A,k),a,limit,None if g['vertices']<50 else 5,file.stem)
def main():
    p=get('V7p_star0:2','wl',['wj','sw','wd','wf','wx','sign'])
    if not len(p.N):p.finish();return
    w=Repair(p)
    for file in sorted(Path('tmp').glob('graph_h*_negative.json')):
        w.process(file,limit=5,tries=2)
    p.show();p.finish()
if __name__=='__main__':main()
