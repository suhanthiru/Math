"""Grow the working set by evaluating missing rows against the cached Gram metric."""
from metric import *
class Grow:
    def __init__(self,z,prefix='inv'):
        self.state=z
        self.t=z.t
        self.base=prefix+'-kernel'
        self.main=np.load(self.base+'.npy',mmap_mode='r')
        self.primary=len(self.main)
        with np.load(self.base+'.npz') as fields:self.table={int(k):fields[k] for k in fields}
        self.idx=[]
        self.cache=None
        self.extra=[]
        self.weights=(.1,1.,1.,.6)
    def extend(self,extra,y):
        z=self.state
        assert all(q>=self.primary for q in extra)
        extra=[int(h) for h in extra if h not in self.extra]
        if not extra and self.cache is not None and hasattr(self,'n'):return
        self.extra+=extra
        sel=np.r_[np.arange(self.primary),np.array(self.extra,int)]
        self.n=k=len(sel)
        self.ix=ix=z.order[sel]
        log('metric extension',k,'adding',len(extra),extra[:20])
        m=self.m=Model(z.h[ix],z.atlas,z.V,z.t,include=(1,3,5),factors=self.weights)
        self.d=z.d[ix]
        self.b=z.n[ix]-self.t*self.d
        basic=m.move
        def apply(x):
            J,v=basic(x)
            for j,u in self.table.items():J[j]-=u@(u.T@J[j])
            return J,v
        m.move=apply
        prev=self.cache if self.cache is not None else self.main
        n0=len(prev)
        K=np.empty((k,k))
        K[:n0,:n0]=prev
        extra=np.arange(n0,k)
        if len(extra):
            # Compute J W J^T columns in blocks. Only pairs actually appearing
            # in each extra host need enter its gradient.
            K[:,n0:]=m.ww*(m.weights@m.weights[n0:].T)
            for j,a in m.m.items():
                V=m.V[j]
                r=len(V);M=V@V.T
                U=self.table.get(j)
                E=a.A[n0:]
                occ=np.flatnonzero(np.diff(E.indptr))
                if not len(occ):continue
                for l in occ:
                    sparse_row=E.getrow(l)
                    xx=sparse_row.indices//r;yy=sparse_row.indices%r
                    used,subs=np.unique(xx,return_inverse=True)
                    rows=sparse.csr_matrix((sparse_row.data,(subs,yy)),shape=(len(used),r))@M
                    prod=np.zeros((r,r))
                    prod[used]=rows
                    if U is not None:prod-=U@(U[used].T@rows)
                    K[:,n0+l]+=(4*a.w[0])*(a.A@prod.ravel())
            err=abs(K[n0:,n0:]-K[n0:,n0:].T).max()
            assert err<1.e-8
            K[n0:,:n0]=K[:n0,n0:].T
        self.active=P=Active(K,self.d,reg=3.e-15)
        self.K=K
        self.cache=K
        P.active=np.r_[y>1.e-10,np.ones(k-len(y),bool)]
        u=np.random.default_rng(585).normal(size=k)
        er=max(abs(K@u-m.predict(m.move(u))[0]))
        log('added columns checked',er)
        assert er<1.e-9
def diagnose(C,name,res,save=True):
    if res is None:return None
    move,y,pred=res
    s=C.state
    log('checking working set and full census',name)
    r0=full_loss(s.atlas,s.V,move,s.h,s.n,s.d,C.t)
    t0=s.t
    wsum=scalar_table(move[1][idx],0,1)
    dd=s.d+rows(features(s.h,5),wsum)
    assert np.all(dd>0)
    r=r0/dd
    error=abs(r0[C.ix]/C.d-pred).max()
    rest=r.copy()
    rest[C.ix]=-np.inf
    threshold=max(r[C.ix])
    violated=np.flatnonzero(rest[s.order]>threshold+5.e-12)
    log('numeric maximum',t0+max(r),'inner',t0+threshold,'peak rank',np.argmax(r[s.order]),'N/D min',min(dd),'error',error,'outside',len(violated),'examples',violated[:15])
    if save and threshold<0 and (len(violated)<5 or max(r)<0):
        s.save(name,C.m,move)
        np.savez(name+'.npz',alpha=y,h=C.m.h,t=t0,r=r,extra=np.array(C.extra),d=dd)
    return violated
def drive(name,initial,etas):
    z=State()
    C=Grow(z)
    x=np.load(initial+'.npz')
    y=x['alpha']
    extra=list(x.get('extra',[]))
    r=x['r'][z.order]
    future=np.flatnonzero(r[C.primary:]>max(r[:C.primary])+1.e-10)+C.primary
    C.extend(extra+list(future),y)
    for eta in etas:
        for rep in range(4):
            res=solve(C,name,eta,limit=12)
            if not res:break
            bad=diagnose(C,name+str(eta),res)
            if bad is None or not len(bad) or len(bad)>100:break
            C.extend(bad,res[1])
if __name__=='__main__':drive(sys.argv[1],sys.argv[2],list(map(int,sys.argv[3:])))
