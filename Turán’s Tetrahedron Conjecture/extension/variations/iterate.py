"""Active-set solves on the simplex and an implicit quadratic correction."""
from prox import *
class Active:
    def __init__(self,K,d,reg=1.e-13):
        self.K=K
        self.d=d
        self.reg=reg
        self.active=np.ones(len(d),bool)
        self.used=np.zeros(len(d),bool)
        self.key=None
        self.warm=None
    def solve(self,b,eta,verbose=False):
        K,d=self.K,self.d
        keep=self.active
        best=len(b)+1;stale=0
        for step in range(70):
            ids=np.flatnonzero(keep)
            if self.key is None or not np.array_equal(ids,self.key):
                sub=K[np.ix_(ids,ids)]
                sub.flat[::len(ids)+1]+=self.reg
                self.cf=linalg.cho_factor(sub,overwrite_a=True,check_finite=False)
                self.key=ids
                del sub
            v,w=linalg.cho_solve(self.cf,np.stack((b[ids],d[ids]),axis=1),check_finite=False).T
            obj=(d[ids]@v-eta)/(d[ids]@w)
            y=v-obj*w
            alpha=np.zeros(len(b))
            alpha[ids]=y
            gap=b-K@alpha-d*obj
            bad0=keep&(alpha< -1.e-12)
            bad1=(~keep)&(gap>1.e-12)
            bad=bad0|bad1
            nb=bad.sum()
            if verbose:log('qp',step,len(ids),int(bad0.sum()),int(bad1.sum()),'obj',round(float(obj)*1e6,6),'gap',max(gap),'min',min(y))
            if not nb:
                self.used|=keep
                return alpha,obj,step
            if nb<best:best=nb;stale=0
            else:stale+=1
            if stale>5:
                badscore=np.maximum(-alpha,(gap/d)/np.maximum(K.diagonal(),1.e-10))*bad
                cnt=max(1,int(best//(2**(stale-5))))
                take=np.argsort(-badscore)[:cnt]
                keep[take]=~keep[take]
            else:
                if step==0 and nb>400 and self.warm is not None:
                    keep[:]=self.warm
                else:keep^=bad
        raise ValueError('active solve did not converge')
def beta_norm(a):
    return math.sqrt(sum((x*x).sum() for x in a[0].values())+a[1]@a[1])
def full_loss(atlas,base,dt,h,n,d,t,which=None,step=100000):
    V,degree_move=dt
    ref=n-t*d
    q=np.zeros(atlas.size)
    for j,u in V.items():
        a=atlas.blocks[j]
        z=base[j]
        q[a.go:a.end]=a.vals((z+u)@(z+u).T-z@z.T)
    wtab=degree(t)@degree_move
    ks=set(atlas.blocks[j].k for j in V)
    if which is None:which=np.arange(len(h))
    out=np.empty(len(which))
    for i in range(0,len(which),step):
        ix=which[i:i+step]
        h0=h[ix]
        z=ref[ix]+rows(features(h0,5),wtab)
        for k in ks:z+=rows(atlas.eval(h0,k),q)
        out[i:i+len(ix)]=z
    return out
def test(name,sz=6800,include='15',eta=35.,niter=9,partial=0):
    h,n,d,sh=moments('first039')
    atlas=Atlas()
    V=[b.V*sh[b.k//2] for b in atlas.blocks]
    order=np.argsort(-n/d)
    ix=order[:sz]
    t=max(n/d)
    log('setting up',sz,'lowest',min(n[ix]/d[ix]),'eta',eta)
    m=Model(h[ix],atlas,V,t,tuple(map(int,include)),partial=partial)
    log('ready')
    K=m.kernel(debug=False)
    P=Active(K,d[ix])
    adj=0.
    b=n[ix]-t*d[ix]
    log('starting proximal solves')
    for s in range(niter):
        alpha,obj,cost=P.solve(b+adj,eta,verbose=(s==0))
        change=m.move(-alpha)
        J,w=change
        q=sum(a.quad(J[i],J[i]) for i,a in m.m.items())
        lin=-K@alpha
        nm=beta_norm(change)
        res=(b+lin+q)/d[ix]
        y=alpha/eta
        log(s,'active',sum(P.active),cost,'µ',round(obj*1e6,6),'µmax',round(max(res)*1e6,6),'norm',round(nm,5),'lin',y@lin,'quad',y@q,'qmax',abs(q).max(),'diff',abs(q-adj).max())
        if abs(q-adj).max()<1.e-13:break
        if not nm<1.0:break
        adj=q
    log('Saving tangent candidate')
    np.savez(name+'.npz',**{'V%d'%i:v for i,v in J.items()},w=w,alpha=alpha,h=h[ix],t=t)
    val=full_loss(atlas,V,change,h,n,d,t)
    r=val/d
    log('linearization test',abs(r[ix]-res).max(),'full max',max(r),'peak',h[np.argmax(r)],'index',np.argmax(r[order]),'violated outside active',sum(r[order[sz:]]>max(res)))
if __name__=='__main__':test(sys.argv[1],int(sys.argv[2]),sys.argv[3],float(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]) if len(sys.argv)>6 else 0)
