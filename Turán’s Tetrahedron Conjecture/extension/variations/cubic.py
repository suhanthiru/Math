"""Third-order reweightings conditioned on four labelled root slots."""
from variations import *
def translate():
    out=[]
    for raw in range(15):
        j=int(raw).bit_count(); sig=(1<<j)-1
        out.append([bitperm(reindex(colex(4,2),p),np.arange(64)) for p in permutations(range(4)) if bitperm(reindex(colex(4,3),p),raw)==sig])
    return out
def cubic_inputs(h):
    ev=features(h,4).reshape(-1,35,3,2)[:,:,:,0]
    u=ev[:,:,0]
    assert np.all(ev%16==u[:,:,None]%16) and np.all(ev>>16==u[:,:,None]>>16)
    return (u&15).astype(int),(u>>16).astype(int),(ev>>4&63).astype(int)
def tensors(h,y,t):
    root,edge,v=cubic_inputs(h)
    fixed=((t-edge)*y[:,None])/35
    size=(4,64,64,64)
    mats=np.zeros(size);allm=np.zeros(size)
    for raw,tr in enumerate(translate()):
        use=(root==raw)
        z=fixed[use]/len(tr)
        w=np.broadcast_to(y[:,None],use.shape)[use]/(35*len(tr))
        a,b,c=v[use].T
        b0=raw.bit_count()
        for f in tr:
            idx=(f[a],f[b],f[c])
            np.add.at(mats[b0],idx,z)
            np.add.at(allm[b0],idx,w)
    def sym(T):
        return sum(T.transpose(0,*p) for p in permutations((1,2,3)))/6
    return sym(mats),sym(allm)
def matprice(M,W,rng):
    use=(W.sum((1,2))>1.e-15)
    M=M[use,:,:][:,use,:][:,:,use]
    W=W[use,:,:][:,use,:][:,:,use]
    n=len(M)
    d=np.arange(n)
    diag=M[d,d,d]
    print('size',n,'min entry',M.min(),'diag',diag.min(),sum(diag<0),'sums',abs(M.sum((1,2))).max(),M.sum(),W.sum(),flush=True)
    # scale coordinates for search by cube root of masses
    scale=1/np.maximum(W.sum((1,2)),1.e-7)**(1/3)
    T=M*scale[:,None,None]*scale[None,:,None]*scale[None,None,:]
    x=rng.exponential(size=(n,100))
    x[:,1:1+n]=np.eye(n)
    x[:,0]=1./scale
    x/=np.linalg.norm(x,axis=0)
    def apply(x):
        tmp=(T.reshape(n*n,n)@x).reshape(n,n,-1)
        return np.einsum('jz,ijz->iz',x,tmp)
    def energy(x):return np.einsum('ij,ij->j',x,apply(x))
    z=energy(x)
    step=np.ones(100)
    for j in range(300):
        grad=apply(x)-z*x
        trial=np.maximum(0,x-grad*step)
        trial/=np.linalg.norm(trial,axis=0)
        u=energy(trial)
        a=u<z
        step[a]*=1.3
        step[~a]*=.5
        x[:,a]=trial[:,a]
        z[a]=u[a]
    out=[]
    for i in np.argsort(z):
        if z[i]>=-1.e-10:continue
        f=x[:,i]*scale
        f=f/f.max()
        x0=np.zeros(64)
        x0[use]=np.round(f*1000)
        p=tuple(map(int,x0))
        if p not in out:out.append(p)
    print('scaled min',min(z),'number',len(out),'first nonzero',sum(a>0 for a in out[0]) if out else 0,flush=True)
    return out
def run(file):
    x=np.load(file)
    y=x['alpha'] if 'alpha' in x else x['dual'];y=y/y.sum()
    h=x['h'];t=float(x['t']) if 't' in x else .5573
    Q,W=tensors(h,y,t)
    rng=np.random.default_rng(321)
    print('total',Q.sum(),W.sum())
    result=[]
    for i,M in enumerate(Q):
        out=matprice(M,W[i],rng)
        result.append(out)
    Path(str(file)+'.cubic').write_text(json.dumps(result))
if __name__=='__main__':run(sys.argv[1])
