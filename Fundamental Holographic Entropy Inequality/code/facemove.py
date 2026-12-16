"""Find tight models by attempting to move a valid inequality inside a face."""
from drops import *
from projgraph import find as seek
from shrink import clean
from tangent import ll
from treecuts import witness,graph

def scan(q,d,k,cap):
    v=(np.array(q)*k+d).tolist()
    f=math.gcd(*v)
    if f>1:v=[x//f for x in v]
    rc=fast(v)
    if rc[0] is False:
        pair,s=witness(v,rc)
        return graph(len(v).bit_length(),pair),s
    if not rc[0]:return
    a=seek(v,cap=cap,limit=2)
    if a:return a[0],a[1]
def moves(tag='P7',limit=520,cap=12000):
    p=fromp(tag,'explore');n=p.n
    X,J=actions()
    q=np.asarray(p.q)
    stab=np.flatnonzero((q[J]==q).all(1))
    path=Path('tmp/moves_'+tag+'.jsonl')
    start=time.monotonic()
    def add(g):
        R=flowcut(g,n)
        assert not np.dot(q,R)
        p.add(np.asarray(R)[J[stab]],lambda i:image(g,X[stab[i]]))
    if path.exists():
        for line in path.read_text().splitlines():add(json.loads(line))
    seen=set()
    while len(p.G)<126 and time.monotonic()-start<limit:
        C=ll(null(np.array(p.used)))
        old=len(p.G)
        print('basis',len(C),'sec',round(time.monotonic()-start,1),flush=True)
        for d in sorted([a*b for a in C for b in (1,-1)],key=lambda a:np.abs(a).sum()):
            if (np.array(p.used)@d).any():continue
            D=min(tuple(y) for y in d[J[stab]])
            if D in seen:continue
            seen.add(D)
            print('direction',len(seen),fmt(d.tolist())[:100],'sec',round(time.monotonic()-start,2),flush=True)
            k=max(2,int(abs(d).max())+1)
            if time.monotonic()-start>limit:break
            for _ in range(3):
                a=scan(p.q,d,k,cap)
                if a is None:print('pass',k,flush=True);break
                g,s=a
                gap=int(np.dot(s,q))
                bad=int(np.dot(s,d))
                print('violated',k,g['vertices'],gap,bad,flush=True)
                assert gap>=0 and k*gap+bad<0
                if not gap:
                    h=clean(g,n)
                    with path.open('a') as out:print(json.dumps(h),file=out)
                    add(h)
                    break
                k=math.ceil(-bad/gap)+1
            if len(p.G)>=126:break
        if len(p.G)==old:break
    p.save()
if __name__=='__main__':
    for t in sys.argv[1:] or ['P7']:moves(t)
