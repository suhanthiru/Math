"""Conditional sign inequalities over six shared slots. Discovery, not verifier."""
from moment8 import *
class SignStore:
    def __init__(self,H,sub,n):
        self.roots=list(slice_root(*objects(H,sub)))
        self.lut={int(z[0]):i for i,z in enumerate(self.roots)}
        self.n=n
        self.k=len(H)
        self.prices=[]
        self.arr=[]
        self.trip=[]
        self.data=[]
        self.M=None
    def update(self,mu,threshold=None):
        m=len(self.roots)
        if threshold is None:threshold=np.zeros(m)
        cnt=pv=bd=0
        self.last=[]
        for j,(r,keys,ix,a,b) in enumerate(self.roots):
            z=mu[ix]/28
            if z.sum()<threshold[j]+1.e-10:continue
            use=z>1.e-12
            sel,inv=np.unique(np.r_[a[use],b[use]],return_inverse=True)
            l,h=np.split(inv,2)
            _,_,p,_,sign=price_rank1(len(sel),l,h,z[use])
            pv+=p
            bd+=min(p+threshold[j],0.)
            if p+threshold[j]< -1.e-10:
                u=np.zeros(len(keys),'i1')
                u[sel]=sign
                col=np.bincount(ix,weights=(u[a]*u[b])/28,minlength=self.k)
                assert abs(col@mu-p)<1.e-8
                cnt+=1
                nz=np.flatnonzero(col!=0)
                self.arr.append(sparse.csc_matrix((np.r_[col[nz],1.],np.r_[nz,self.k+j],[0,len(nz)+1]),shape=(self.k+m,1)))
                self.data.append((j,u))
                self.last.append((j,p,u))
        log('sign pricing',cnt,pv,bd)
        if cnt:
            if self.M is not None:self.arr.insert(0,self.M)
            self.M=sparse.hstack(self.arr,format='csc')
            self.arr=[]
        return cnt
    def gram(self,c,keep=1.e-11):
        trip=[];sel=[]
        for t,(j,u) in zip(c,self.data):
            if t>keep:
                r,keys=self.roots[j][:2]
                sel.append((r,t,len(u)))
                trip.append(np.stack((keys,u),axis=1).astype('i4'))
        return np.array(sel),np.vstack(trip)
def main(name,file,cut,niter,cap=1.,q=1.,use_stationary=False):
    z=np.load(name+'.npz')
    t=float(z['t'])
    y=z['y'].copy()
    y/=sum(y)
    if cut<0:cut=(y>0).sum()
    mask,sub=rows(file)
    sel=sub.max(axis=1)<cut
    H,ch=mask[sel],sub[sel]
    T=SignStore(H,ch,cut)
    m=len(T.roots)
    P=projection(ch,cut)
    if use_stationary:
        B,ids=coeffs(H,t)
        D=sparse.hstack([-P,B])
        d=B.shape[1]
    else:D=-P;d=0;ids=[]
    A=sparse.vstack((D,sparse.csr_matrix((m,D.shape[1]))),format='csc')
    b=np.r_[np.zeros(len(H)),np.full(m,q)]
    g=y[:cut]
    log('start',len(H),cut,m,d,'q',q,'cap',cap)
    for it in range(niter):
        M=A if T.M is None else sparse.hstack([A,T.M],format='csc')
        c=np.r_[g,np.zeros(d),np.full(len(T.data),3.e-10)]
        bounds=[(-1,cap)]*cut+[(-1,1)]*d+[(0,None)]*len(T.data)
        lp=linprog(c,A_ub=M,b_ub=b,bounds=bounds,method='highs',
            options={'dual_feasibility_tolerance':1.e-9,'primal_feasibility_tolerance':1.e-9})
        assert lp.success,lp.message
        dual=-lp.ineqlin.marginals
        v,r=dual[:len(H)],lp.x[:cut]
        w=lp.x[cut:cut+d];C=lp.x[cut+d:]
        log('lp',it,'columns',len(T.data),'price',r@g,'active',sum(v>0),'combined',sum(C>0),'remaining',np.linalg.norm(g-P.T@v,1))
        if T.M is not None:
            info,F=T.gram(C)
            np.savez(name+'-psd'+str(cut)+'x'+str(q)+('d' if d else '')+'.npz',
                     h=z['h'][:cut],r=r,info=info,F=F,w=w,keys=ids,mu=v,t=t)
        if not T.update(v,dual[len(H):]):break
if __name__=='__main__':main(sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),*map(float,sys.argv[5:]))
