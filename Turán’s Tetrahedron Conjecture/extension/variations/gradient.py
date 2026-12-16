"""Analyze the KKT residual for the rounded Gram update at fixed dual masses."""
from adaptive import *
def start(initial,base='trial',prefix='inv'):
    z=State(base)
    C=Grow(z,prefix=prefix)
    x=np.load(initial+'.npz')
    y=x['alpha']
    extra=list(x.get('extra',[]))
    r=x['r'][z.order]
    future=np.flatnonzero(r[C.primary:]>max(r[:C.primary])+1.e-10)+C.primary
    key=Path(initial+'-refresh.npy')
    if key.is_file():
        C.cache=np.load(key,mmap_mode='r')
        C.extra=list(extra)
    C.extend(list(extra)+list(future),y)
    if not key.is_file() and not any(int(k) not in extra for k in future):np.save(key,C.K)
    y=np.r_[y,np.zeros(C.n-len(y))]
    V,w,info=read(initial,z.atlas)
    move=({i:V[i]-z.V[i] for i in C.m.m},w-z.w)
    return C,y,move
def spectrum(C,y,move):
    m=C.m
    log('base norm',beta_norm(move),'ref dual level',C.d@y,'degree residual',np.linalg.norm(m.weights.T@y))
    log('index kind rank low high finite-gap zeros descent norm original-cov')
    for j,a in m.m.items():
        u=move[0][j]
        v=m.V[j]
        n=a.a.n
        B=(a.A.T@y).reshape(n,n)*a.w[0]
        use=np.flatnonzero(np.max(abs(B),axis=0)>1.e-17)
        if not len(use):continue
        H=B[np.ix_(use,use)]
        e,Q=linalg.eigh(H,overwrite_a=True,check_finite=False)
        vv=np.square(Q.T@(v+u)[use]).sum(axis=1)
        log('sp',j,a.a.k,len(use),'range',float('%.4g'%e[0]),float('%.4g'%e[-1]),'neg',sum(e< -1e-12),'weighted neg', '%.4g'%((e[e<0]@vv[e<0])/a.w[0]),'descent','%.4g'%np.linalg.norm(e*np.sqrt(vv)),'change',round(np.linalg.norm(u),6),'energy', '%.4g'%((e@vv)/a.w[0]))
    log('full')
if __name__=='__main__':spectrum(*start(sys.argv[1]))
