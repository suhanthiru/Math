"""Root coefficients are now also allowed to depend on the private flag.
The conditional displacement at R is the mean of (k+1) signed atoms.
All routines here use floating point for discovery.
"""
from variations import *
def maps(k,raw):
    j=raw.bit_count()
    num=64 if k==4 else 16
    for p in permutations(range(k)):
        if bitperm(reindex(colex(k,3),p),raw)!=(1<<j)-1:continue
        f=reindex(colex(4,2),p) if k==4 else reindex(colex(4,3),(*p,2,3))
        perm=bitperm(f,np.arange(num))
        yield (np.array((*p,k))[:,None]*num+perm).ravel()
def invariants(k,T):
    m,l,d=T.shape[:3]
    assert d==l
    N=k+1
    s=T.transpose(0,2,1,4,3)
    x=((T+s)/2).transpose(0,3,1,4,2).reshape(m,l*N,l*N)
    G=np.zeros(((4 if k==4 else 1),l*N,l*N))
    for r in range(m if k==2 else 15):
        a=list(maps(k,r))
        for v in a:G[r.bit_count()][np.ix_(v,v)]+=x[r]/len(a)
    return G
def transform(k,G):
    m,d,_=G.shape
    out=np.zeros((16 if k==4 else 1,d,d))
    for r in range(15 if k==4 else 1):
        a=list(maps(k,r))
        for v in a:out[r]+=G[r.bit_count()][np.ix_(v,v)]/len(a)
    return out.reshape(len(out),k+1,-1,k+1,d//(k+1)).transpose(0,2,4,1,3)
def raw4(H):
    a=features(H,4)
    f=a[:,0::2].astype(int);m=a[:,1::2].astype(int)-(1<<17)
    # X, Y are the two private leaves. a fourth independent role is
    # unnecessary. high contains 6 within-root pairs, 4 each from a
    # root to X or Y respectively, and the pair X,Y.
    key=f%65536
    high=(m>>4&63)|((m>>8)&(15<<6))|((m& (15<<10)))|((f>>2)&(1<<14))
    return key,high
def raw2(H):
    h=H.astype('i8')
    ar=np.empty((len(h),1260),dtype='i4')
    edge=np.empty_like(ar)
    j=0
    triples=colex(7,3)
    slots=[(a,b,i,p,k,q,z) for a,b in combinations(range(7),2)
           for i,p,k,q,z in permutations(sorted(set(range(7))-{a,b})) if i<k]
    f=[(0,1,2),(0,1,3),(0,2,3),(1,2,3),(0,1,4),(0,1,5),(0,4,5),(1,4,5)]
    e=[(0,1,6),(0,2,6),(1,2,6),(0,4,6),(1,4,6),(2,4,6)]
    def data(t):
        ix=np.array([[triples.index(tuple(sorted(r[u] for u in a))) for r in slots] for a in t],dtype='i4')
        return sum((((h[:,None]>>b[None,:])&1)<<j).astype('i4') for j,b in enumerate(ix))
    return data(f),data(e)
def index(k,keys):
    if k==4:return keys%16*4096+(keys>>4)%64*64+(keys>>10)
    return (keys&15)*16+(keys>>4)
def score(k,H,y):
    key,high=(raw4 if k==4 else raw2)(H)
    a=index(k,key).ravel()
    weights=np.broadcast_to(y[:,None]/key.shape[1],key.shape).ravel()
    raw=16 if k==4 else 1
    n=64 if k==4 else 16
    T=np.empty((raw,n,n,k+1,k+1))
    flat=T.reshape(-1,k+1,k+1)
    Y=np.bincount(a,weights,minlength=len(flat)).reshape(raw,n,n,1,1)
    T.fill(0)
    for b,(i,j) in enumerate(colex(k+2,2)):
        m=np.bincount(a,weights*((high.ravel()>>b)&1),minlength=len(flat))
        if j<k:
            flat[:,i,j]=flat[:,j,i]=m
        elif j==k:flat[:,k,i]=m
        elif j==k+1:flat[:,i,k]=m
    return T,Y
def restricted(k):
    n=64 if k==4 else 16
    R=np.zeros((n*(k+1),n+k))
    R[k*n:,k:]=np.eye(n)
    for j in range(k):R[j*n:(j+1)*n,j]=1
    return R
def price(h,y,t,k):
    T,Y=score(k,h,y)
    G=invariants(k,t*Y-T)
    R=restricted(k)
    small=R.T@G@R
    mix=Mixed(k)
    count=cols(features(h,k),y,mix.count)
    old=mix.matrix(count,t)
    print(k,'restriction residual',np.max(abs(old-small)),flush=True)
    assert np.max(abs(old-small))<2.e-11
    for j,b in enumerate(G):
        ev,V=np.linalg.eigh(b)
        use=np.flatnonzero(ev< -1.e-9)
        print('type',k,j,'negative',len(use),'extrema',ev[0],ev[-1],'negative trace',ev[use].sum(),'restricted',np.linalg.eigvalsh(old[j])[0],flush=True)
        v=V[:,0]
        Z=np.zeros_like(G);Z[j]=np.outer(v,v)
        raw=transform(k,Z)
        assert abs(np.sum(raw*(t*Y-T))-ev[0])<2.e-11
    return G
def main(name):
    z=np.load(name+'.npz')
    v=z['alpha']>1.e-13
    h=z['h'][v];y=z['alpha'][v]
    t=float(z['t']+z['r'].max())
    print('objective',t,'active',len(h),flush=True)
    for k in (4,2):
        g=price(h,y,t,k)
        np.save(name+'-H%d.npy'%k,g)
if __name__=='__main__':main(sys.argv[1])
