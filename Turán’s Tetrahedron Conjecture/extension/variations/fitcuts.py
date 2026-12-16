"""Fit an additional PSD cone against the inverse of the current Gram tangent metric.
Floating-point choices are exploratory. The integer checker consumes the updated factors."""
from restart import *
from scipy import optimize
families={2:'mixed2',4:'mixed4',6:'hessian'}
def active(base,ref,prefix):
    z=State(base)
    K=np.load(prefix+'-kernel.npy',mmap_mode='r')
    order=z.order[:len(K)]
    with np.load(ref+'.npz') as f:
        H=f['h'];y=f['alpha']
        b={int(h):i for i,h in enumerate(z.h[order])}
        keep=y>1.e-14
        p=np.array([b[int(h)] for h in H[keep]],int)
        ids=order[p]
        t=float(f['t']+f['r'].max())
        return z,ids,K[np.ix_(p,p)],y[keep],t,f['d'][ids]
def candidate_dirs(data,info,y,t):
    basis=[]
    for k,op in data.Op.items():
        V=op.matrix(data.design[k].T@y,t)
        ev,U=np.linalg.eigh(V)
        log('price',k,len(V),ev.min(),ev[ev<0].sum(),np.count_nonzero(ev< -1.e-10))
        order={g:i for i,g in enumerate(op.labels)}
        pairs=[(order[g],z,c) for g,z,c in info[families[k]]]
        # Keep previous directions, augment with rounded negative modes.
        for j,l in zip(*np.where(ev< -1.e-10)):
            vec=np.rint(40000*U[j,:,l]).astype('i8')
            if vec@V[j]@vec<0:
                pairs.append((int(j),vec.tolist(),0))
        for j,z,c in pairs:
            norm2=np.dot(z,z)/1.e6
            basis.append((k,int(j),z,c,float(norm2)))
    return basis
def matrix(data,basis,t):
    mats=[]
    for k,op in data.Op.items():
        part=[(j,np.array(z)/np.sqrt(n2)) for q,j,z,_,n2 in basis if k==q]
        mat=np.empty((len(data.h),len(part)))
        size={6:800,4:6,2:30}[k]
        for i in range(0,len(part),size):
            tab=op.batch(part[i:i+size],t)
            val=data.design[k]@tab
            mat[:,i:i+size]=val.toarray() if sparse.issparse(val) else val
        mats.append(mat)
    return np.concatenate(mats,axis=1)
def build(base,prefix,ref,name,roots):
    z,ids,K,y,t,d=active(base,ref,prefix)
    info=json.loads(Path(ref+'.json').read_text())
    h=z.h[ids]
    log('start',len(ids),len(h),t,d@y, 'y',min(y),max(y))
    data=Data(h,roots=roots)
    B=candidate_dirs(data,info,y,t)
    X=matrix(data,B,t);del data
    p=X.T@y
    w=np.array([q*norm2/1.e12 for _,_,_,q,norm2 in B])
    for k in roots:
        for old in (0,1):
            keep=np.array([k==j and bool(c)==old for j,_,_,c,_ in B])
            if not keep.any():continue
            log('basis',k,old,'columns',sum(keep),'primal trace',sum(w[keep]),'price range',p[keep].min(),p[keep].max(),'existing cost',w[keep]@p[keep])
    log('inverse start')
    K.flat[::len(d)+1]+=3.e-15
    cf=linalg.cho_factor(K,overwrite_a=True,check_finite=False)
    U=linalg.cho_solve(cf,np.column_stack((d,X)),check_finite=False)
    V=U[:,1:]-np.outer(U[:,0],d@U[:,1:]/(d@U[:,0]))
    T=X.T@V;T=(T+T.T)/2
    log('geometry',T.diagonal().min(),np.median(T.diagonal()),T.diagonal().max())
    for k in roots:
        for old in (0,1):
            keep=np.array([k==j and bool(c)==old for j,_,_,c,_ in B])
            if not keep.any():continue
            ratio=p[keep]/np.sqrt(T.diagonal()[keep]+1.e-14)
            log('normalized',k,old,'n',sum(keep),'best',ratio.min(),'norm',np.linalg.norm(ratio))
    np.savez(name+'-fit.npz',h=h,y=y,d=d,t=t,w=w,p=p,T=T)
    Path(name+'-fit.json').write_text(json.dumps(B))
    return B,T,w,p
def nnfit(T,w,p,reg=0.02,step=2.e5,cap=0.5):
    # Minimize .5 a^T (T + reg I) a + step p.a with a >= -w
    n=len(w)
    H=T+np.eye(n)*reg
    b=step*p
    lo=-w
    hi=np.full(n,cap)
    low=(b+lo*H.diagonal()>=0)
    high=(b+hi*H.diagonal()<=0)
    for j in range(60):
        v=np.zeros(n)
        free=~(low|high)
        v[low]=lo[low];v[high]=hi[high]
        v[free]=linalg.solve(H[np.ix_(free,free)],(-b-H@v)[free],assume_a='pos',check_finite=False)
        g=b+H@v
        a=(low & (g>=-1.e-12))|(free & (v<lo-1.e-13))
        c=(high & (g<=1.e-12))|(free & (v>hi+1.e-13))
        if (a==low).all() and (c==high).all():break
        low,high=a,c
    else:raise ValueError('did not converge')
    return np.clip(v,lo,hi)
def trial(name):
    L=np.load(name+'-fit.npz')
    T,w,p,y=[L[a] for a in ('T','w','p','y')]
    for reg in (1.e4,1.e3,1.e2,1.,.01):
        for step in (10000,150000,1000000):
            v=nnfit(T,w,p,reg,step)
            log('fit',reg,step,'predicted mu',round(1.e6*p@v,7),'norm',np.linalg.norm(v),'proj',np.sqrt(v@T@v),'mass',np.sum(w+v),'max',np.max(w+v))
if __name__=='__main__':
    if sys.argv[1]=='trial':trial(sys.argv[2])
    else:
        r=tuple(map(int,sys.argv[5])) if len(sys.argv)>5 else (2,4,6)
        build(*sys.argv[1:5],r)
        trial(sys.argv[4])
