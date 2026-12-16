"""Move full Gram factors at one-, three- and five-root blocks."""
from base import *
from iterate import Active,full_loss,beta_norm
def initial(h):
    old=np.load('trial.npz')
    dual={int(x):y for x,y in zip(old['h'],old['alpha']/40)}
    return np.array([dual.get(int(x),0.) for x in h])
class Cached:
    def __init__(self,state,weights,three=True,total=6900):
        self.state=z=state
        self.w=weights
        self.n=k=total
        self.ix=ix=z.order[:k]
        self.t=z.t
        self.m=m=Model(z.h[ix],z.atlas,z.V,self.t,include=(1,3,5) if three else (1,5),factors=weights)
        self.d=z.d[ix];self.b=z.n[ix]-z.t*self.d
        K=self.K=np.zeros((k,k))
        log('loading Jacobian kernel')
        for r in [1,3,5]:
            if r==3 and not three:continue
            if r==3:
                V=np.load('K3more.npy' if k>6900 else 'K3.npy',mmap_mode='r')[:k,:k]
                K+=V*weights[1]
                continue
            for j,a in m.m.items():
                if a.a.k==r:a.addK(m.V[j],K)
        cc('reflection',k,K)
        K+=m.ww*(m.weights@m.weights.T)
        log('scaled total',stats(K.diagonal()))
        v=initial(m.h)
        test=K@v
        val0=m.move(v)
        pred,_=m.predict(val0)
        log('kernel error',max(abs(test-pred)),'initial energy',v@test,'norm',beta_norm(val0))
        assert max(abs(test-pred))<1.e-10
        self.active=P=Active(K,self.d,reg=1.e-14)
        P.active=(v>1.e-10)
    def probe(self,name,eta,limit=12):
        m=self.m;s=self.state
        log('probe',eta)
        P=self.active
        adj=0.
        attempts=[]
        for step in range(limit):
            alpha,obj,cost=P.solve(self.b+adj,eta,verbose=(step==0))
            grad=self.K@alpha
            move=m.move(-alpha)
            q=sum(a.quad(move[0][i],move[0][i]) for i,a in m.m.items())
            y=alpha/eta
            pred=(self.b-grad+q)/self.d
            dif=abs(q-adj).max()
            log(step,'support',sum(P.active),'loops',cost,'max μ',max(pred)*1e6,'avg μ',y@(self.b-grad+q)*1.e6,'step',beta_norm(move),'res μ',dif*1e6)
            attempts.append(max(pred))
            if dif<3.e-12:break
            if beta_norm(move)>.5 or (step>2 and max(pred)>1.e-4):return None
            adj=q
        if max(pred)>0.:return None
        log('checking census for',name)
        r=full_loss(s.atlas,s.V,move,s.h,s.n,s.d,self.t)/s.d
        log('census estimate',self.t+max(r),'peak index',np.argmax(r[s.order]),'error',max(abs(r[self.ix]-pred)),'outside violated',sum(r[s.order[self.n:]]>max(pred)+1.e-12))
        if self.t+max(r)<self.t:
            s.save(name,m,move)
            np.savez(name+'.npz',alpha=y,h=m.h,t=self.t,r=r)
        return r
if __name__=='__main__':
    z=State()
    prefix=sys.argv[1]
    weights=list(map(float,sys.argv[2].split(',')))
    log('loading',weights)
    C=Cached(z,weights,three=bool(weights[1]))
    for eta in map(int,sys.argv[3:]):
        C.probe(prefix+str(eta),eta)
