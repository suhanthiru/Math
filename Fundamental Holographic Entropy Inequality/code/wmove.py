"""Independent tight witnesses for W8 by testing small perturbations."""
from wrank import *
from projgraph import find
from treecuts import witness

def findone(p,d,k,cap=18000):
    v=(p.q*k+up(d)).tolist()
    v=[a//math.gcd(*v) for a in v]
    n,L,R=terms(v)
    if max(len(L),len(R))>64:return
    rc=fast(v,cap=9000)
    print('test',k,rc[0],rc[1][0],p.time(),flush=True)
    if rc[0] is False:
        t,s=witness(v,rc)
        g=graph(8,t)
    else:
        if not rc[0]:return
        z=find(v,cap=cap,limit=1.3)
        if not z:return
        g,s,_=z
    gap=int(np.dot(p.q,s))
    fail=int(np.dot(up(d),s))
    assert gap>=0 and gap*k+fail<0
    print('refutation',k,g['vertices'],'q',gap,'derivative',fail,p.time(),flush=True)
    if gap==0:
        h=clean(g,n)
        assert int(np.dot(flowcut(h,8),up(d)))<0
        p.include(h)
        return 0
    return math.ceil(-fail/gap)

def run(tag,name='a',start=0,step=1,limit=400,cap=12000):
    p=Manager(tag)
    p.file=Path('tmp/work_'+name+'_'+p.name+'.jsonl')
    if p.file.exists():
        for s in p.file.read_text().splitlines():p.include(json.loads(s),False)
    try:N=ll(p.N)
    except Exception:N=p.N
    sort=sorted(N,key=lambda u:sum(abs(u)))
    for i,d in enumerate(sort):
        if i%step!=start:continue
        for s in (1,-1):
            if p.time()>limit:break
            if not len(p.N) or (np.array(p.R)@up(d)).any():continue
            print('axis',i,s,p.time(),flush=True)
            k=max(1,int(np.abs(d).max()))
            for rep in range(3):
                out=findone(p,s*d,k,cap)
                if out is None or out==0:break
                k=out
    p.show();p.finish()
if __name__=='__main__':run(sys.argv[1],sys.argv[2],*map(int,sys.argv[3:]))
