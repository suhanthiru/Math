"""Build a larger tight graph pool by connecting marked roots."""
from drops import *
from rootcut import states,diff,link
def pool(p):
    n=p.n
    names={}
    def include(a,g,index):
        key=a.tobytes()
        if key not in names or names[key][0]['vertices']>g['vertices']:
            names[key]=(g,index)
    for g in p.G:
        Z,e=states(g,n)
        assert not (e@p.q)
        for i,z in enumerate(Z):include(z,g,i)
    print('root profiles',len(names),flush=True)
    return names
def split(names):
    Z=np.stack([np.frombuffer(s,np.int8) for s in names])
    return Z,list(names.values())

def connect(p,N,idx=0,rounds=50,extra=0):
    start=time.monotonic()
    Z,G=split(N)
    print('pool',len(Z),'flex',int((Z==0).any(1).sum()),flush=True)
    q=np.asarray(p.q)
    C=np.array(p.used)
    W=null(C)
    print('null',len(W),flush=True)
    pairs=0
    rng=np.random.default_rng(idx)
    for i,z in enumerate(Z):
        hit=np.nonzero(diff(z,Z[:i])@q==0)[0]
        if not len(hit):continue
        pairs+=len(hit)
        R=diff(z,Z[hit])
        if len(W)>1:
            val=R@W.T
            if np.any(val):
                keep=pick(val)
                A=[]
                for j in hit[keep]:
                    g,a=G[i];h,b=G[j];assert a!=b or a>p.n
                    big=link(p.n,g,h,a,b)
                    A.append(big)
                X=np.stack([flowcut(g,p.n) for g in A])
                p.add(X,lambda k:A[k])
                W=null(np.array(p.used))
                print('new',i,len(W),'sec',round(time.monotonic()-start,1),flush=True)
                if len(W)==1:break
        if extra and len(N)<extra:
            for j in rng.permutation(hit)[:rounds]:
                for u,w in [(i,j),(j,i)]:
                    y=np.where(Z[u],Z[u],Z[w])
                    key=y.tobytes()
                    if key in N:continue
                    g,a=G[u];h,b=G[w]
                    if g['vertices']+h['vertices']>100:continue
                    # Scale prior capacities to preserve all old minimum cuts.
                    def scale(g):return dict(vertices=g['vertices'],edges=[[i,j,2*k] for i,j,k in g['edges']])
                    big=link(p.n,scale(g),scale(h),a,b)
                    N[key]=(big,a)
    print('pairs',pairs,'next',len(N),'sec',round(time.monotonic()-start,1),flush=True)

def go(tag='P7'):
    p=fromp(tag,'linked')
    N=pool(p)
    for lim in [1800,5200,0]:
        m=len(N)
        connect(p,N,idx=m,extra=lim)
        if len(N)==m or len(p.G)==126:break
    p.save()
if __name__=='__main__':
    for t in sys.argv[1:] or ['P7']:go(t)
