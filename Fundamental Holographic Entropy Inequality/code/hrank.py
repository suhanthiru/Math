"""Find an actual basis of tree graph models modulo the old tight rows."""
from stars import *
from fastmed import fast
from rank import flowcut,basis,check
from treecuts import graph,evaltree
from lift_rank import coords
from tightrank import pick
from probe import load
from shrink import clean

def previous(tag):
    t=tag.split('_')[0]
    if t=='F7':G=json.load(open('certificates/F7_tight_1.json'))['graphs']
    else:
        G=json.load(open(f'certificates/{t}_tight.json'))['graphs']
        G.append(json.load(open(f'certificates/{t}_extra.json')))
    def perm(i):return i+(i>=7)
    return [dict(vertices=g['vertices']+1,edges=[[perm(i),perm(j),w] for i,j,w in g['edges']]) for g in G]

def score(tag,store=False):
    v=load(tag);q=np.array(v)
    n,L,R=terms(v)
    rc,s=fast(v)
    if not rc:return
    start=time.monotonic()
    m,P,T=s
    X=np.array([x for x,y in P],np.uint64);Y=np.array([y for x,y in P],np.uint64)
    values=[];size=[]
    for i,t in enumerate(T):
        values.append(i if t is None else tuple(values[j] for j in t))
        size.append(0 if t is None else 1+sum(size[j] for j in t))
    assert max(size)<15000
    W,A=map(np.stack,zip(*(evaltree(n,z) for z in values)))
    assert not (A@q).any()
    a=[];b=[]
    for i in range(0,m,90):
        J=np.arange(i,min(m,i+90))
        ii,jj=np.nonzero((np.bitwise_count(X[J,None]^X[None,:])==np.bitwise_count(Y[J,None]^Y[None,:]))&
                         (J[:,None]>np.arange(m)))
        a.extend(J[ii]);b.extend(jj)
    cost=np.array(size)[a]+np.array(size)[b]
    order=np.argsort(cost,kind='stable')
    D=coords(8)
    keep=[];TQ=np.zeros((0,128));rows=[]
    for off in range(0,len(order),2048):
        take=order[off:off+2048]
        i=np.asarray([a[k] for k in take]);j=np.asarray([b[k] for k in take])
        S=A[i]+A[j]+(W[i]^W[j])
        assert not (S@q).any()
        H=D(S).astype(float)
        F=H-H@TQ.T@TQ
        if abs(F).max()<1.e-7:continue
        ids=pick(F,tol=1.e-6)
        if not len(ids):continue
        keep.extend(take[ids]);rows.extend(S[ids])
        TQ=np.linalg.qr(D(np.array(rows)).astype(float).T,mode='reduced')[0].T.copy()
        if len(rows)==128:break
    print(tag,'trees',m,'pairs',len(a),'rank',126+len(rows),'size',max(cost[keep]),'sec',round(time.monotonic()-start,2),flush=True)
    if store or len(rows)==128 or tag in ['V7p_star0:2','V7p_star0:1']:
        name=tag.replace(':','_')
        graphs=[graph(8,(values[a[k]],values[b[k]])) for k in keep]
        assert len(basis(D(np.array(rows)).tolist())[0])==len(rows)
        obj=dict(q=v,graphs=graphs,values=np.array(rows).tolist())
        Path('tmp/htree_'+name+'.json').write_text(json.dumps(obj,separators=(',',':')))
        if store and len(rows)==128:
            G=previous(tag)
            H=check(G+graphs,8,v)
            assert H[-len(rows):]==np.array(rows).tolist()
            print(name,'verified tight rank 254',flush=True)
    return len(rows)
if __name__=='__main__':
    for tag in sys.argv[1:]:
        if tag=='all':
            for p in sorted(Path('tmp').glob('hlive_*.jsonl')):
                for k in range(len(p.read_text().splitlines())):score(p.stem[6:]+':'+str(k))
        else:score(tag.rstrip('!'),tag.endswith('!'))
