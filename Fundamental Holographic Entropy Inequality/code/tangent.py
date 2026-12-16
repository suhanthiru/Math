"""Explore directions inside a candidate face by maximizing only on tight graphs."""
from drops import *
from verify import verify
from shrink import clean
def loadcert(d,tag='P7'):
    x=np.load('tmp/grid_'+tag+'drop'+str(d)+'.npz')
    v=x['q'].tolist()
    c=dict(n=6,mode='real',k=1,reduced=False,vector=v,table=list(zip(x['X'].tolist(),x['Z'].tolist())))
    verify(c)
    return c
def tryone(c,p,limit=35):
    z=reduction(c,p)
    sol,g=network(z,limit=limit,verbose=True)
    if g:
        r=flowcut(g,6)
        assert np.dot(r,c['vector'])==0 and np.dot(r,p)>0
        print('witness',g['vertices'],len(g['edges']),np.dot(r,p),flush=True)
        return g,r

def ll(N):
    return np.array(sp.Matrix(N.tolist()).lll().tolist(),np.int64)

def runstep(d,tag='P7',nd=4,timeout=35):
    p=fromp(tag,'t')
    c=loadcert(d,tag)
    n=7
    P,J=actions()
    q0=np.array(p.q)
    stab=np.flatnonzero((q0[J]==q0).all(1))
    def add(g):
        H=embed(g,7,[d])
        R=flowcut(H,7)
        a=np.array(R)[J[stab]]
        assert not (a@q0).any()
        p.add(a,lambda i:image(H,P[stab[i]]))
    path=Path(f'tmp/tangent_{tag}_{d}.jsonl')
    if path.exists():
        for s in path.read_text().splitlines():add(json.loads(s))
    N=ll(null(np.array(p.used)))
    W=np.array(c['vector'])
    def key(z):return int(((z<0)&(W==0)).sum()),int(((z!=0)&(W==0)).sum()),int(np.abs(z).sum())
    M=[(np.asarray(project((a*b).tolist(),[d])),a*b) for a in N for b in [-1,1]]
    seen=set();cnt=0
    for z,a in sorted(M,key=lambda h:key(h[0])):
        if not z.any() or tuple(z) in seen or (np.array(p.used)@a).any():continue
        seen.add(tuple(z))
        if cnt>=nd:break
        cnt+=1
        print('drop',d,'number',cnt,'key',key(z),fmt(z.tolist()),flush=True)
        res=tryone(c,z.tolist(),timeout)
        if res is None:continue
        g,r=res
        h=clean(g,6)
        assert np.dot(flowcut(h,6),z)>0
        with path.open('a') as fh:print(json.dumps(h),file=fh)
        add(h)
    print('rank',len(p.G),flush=True)
if __name__=='__main__':
    for d in sys.argv[1:]:runstep(int(d),nd=4,timeout=35)
