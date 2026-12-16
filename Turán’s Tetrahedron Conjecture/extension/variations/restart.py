"""Rebuild the proximal metric at an improved certificate. Discovery only."""
from refine import *
from types import SimpleNamespace
def fresh(name):
    if Path(name+'-base.npz').exists():return State(name)
    z=State()
    V,w,info=read(name,z.atlas)
    td=w-z.w
    move=({j:v-z.V[j] for j,v in enumerate(V)},td)
    loss=full_loss(z.atlas,z.V,move,z.h,z.n,z.d,z.t)
    d=z.d+rows(features(z.h,5),scalar_table(td[idx],0,1))
    n=loss+z.t*d
    assert min(d)>.1
    active=np.load(name+'.npz')
    assert abs(n/d-(active['t']+active['r'])).max()<1.e-8
    log('restart',name,'max',max(n/d),'min den',min(d))
    np.savez(name+'-base.npz',h=z.h,n=n,d=d)
    return State(name)
def weights():
    return (.1,1.,1.,.6)
def support(z,N,name):
    x=np.load(name+'.npz')
    lookup={int(g):i for i,g in enumerate(z.h[z.order[:N]])}
    y=np.zeros(N)
    for h,v in zip(x['h'],x['alpha']):
        if v>1.e-13:y[lookup[int(h)]]=v
    log('active',sum(y>1.e-13),'positions',np.max(np.flatnonzero(y)),'min',np.min((z.n/z.d)[z.order[:N]]))
    return y
def build(z,tag,y,tau,cut):
    base=tag+'-kernel'
    if Path(base+'.npy').is_file():return
    n=len(y)
    C=SimpleNamespace(n=n)
    C.m=Model(z.h[z.order[:n]],z.atlas,z.V,z.t,include=(1,3,5),factors=weights())
    log('computing tangent kernel')
    C.K=C.m.kernel()
    log('eigenspace metric start')
    table=calibration(C,y,tau,cut)
    np.savez(base+'.npz',**{str(j):v for j,v in table.items()})
    np.save(base+'.npy',C.K)
def setting(name,tag,N,tau,cut):
    z=fresh(name)
    y=support(z,N,name)
    build(z,tag,y,tau,cut)
    C=Grow(z,prefix=tag)
    C.weights=weights()
    C.extend([],y)
    return z,C,y
def probe(name,tag,N,tau,cut,eta,steps):
    z,C,y=setting(name,tag,N,tau,cut)
    m=C.m
    G=m.move(y)
    for step in steps:
        try:pt=precondition(m,z.V,y,step,C.weights,wd=C.weights[-1])
        except linalg.LinAlgError as e:log(str(e));continue
        target=add(pt,G,eta)
        log('step',step,'beta',beta_norm(pt),'direction norm',np.linalg.norm(pt[1]))
        for rep in range(8):
            d=change_den(C,pt)
            res=reproject(C,target,eta,d,limit=13)
            if res is None or max(res[2])>=0:break
            bad=diagnose(C,tag+str(step),res)
            if not len(bad) or len(bad)>500:break
            C.extend(bad,res[1])
if __name__=='__main__':probe(sys.argv[1],sys.argv[2],int(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5]),int(sys.argv[6]),list(map(int,sys.argv[7:])))
