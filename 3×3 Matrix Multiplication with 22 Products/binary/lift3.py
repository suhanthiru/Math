"""Recover every three-term lift over F2 for a given profile list of T/L.
The three-point branch enumerates two shared rank-two slice decompositions.
The double-point branch enumerates the affine rank-one and rank-two fibers.
"""
from crosslift import *
import json, itertools, re

ROOT=Path(__file__).resolve().parent
def decode479():
    data=json.loads((ROOT/'input479.json').read_text())
    v=int(data['VT'],0)
    reps=[min(x,x^1,x^10,x^11)for x in range(512)]
    points=sorted(set(reps)-{0})
    alphabet=[(v>>(9*k))&511 for k in range(127)]
    assert set(alphabet)==set(points)
    need=Counter()
    for row in data['leaves']:
        labels=list(map(int,row['labels'].split(',')))
        assert len(labels)==20 and labels==[(int(row['pl'])>>(7*k))&127 for k in range(20)]
        xs=[alphabet[k]for k in labels]
        assert sum(any(rank(v^x)==1 for v in [0,1,10,11])for x in xs)>=13
        yield tuple(points.index(x)for x in xs),row['sat']
def validate479():
    text=(ROOT/'ten479.txt').read_text(encoding='utf-8-sig')
    rows=[tuple(map(int,l.split()))for l in text.strip().splitlines()]
    expected=list(decode479())
    assert len(expected)==10 and [k for k,v in expected]==rows
    assert sum(v for k,v in expected)==540
    return expected

def fiber(probe,m):
    ev={x:evaluate(m,x)for x in probe.points}
    low={}
    for u,v,piv,free in probe.tests:
        z=solve(piv,ev[u]|ev[v]<<9)
        if z is None:continue
        a=m^coordinates(probe.ps,z)
        for i in range(1<<len(free)):
            if i:
                h=free[(i&-i).bit_length()-1];z^=h;a^=coordinates(probe.ps,h)
            if rank_at_most_two(a):
                assert a!=0
                low[z]=a
    r1=[];r2=[]
    for z,a in low.items():
        p=rankone(a)
        if p:r1.append((z,p))
        else:r2.append((z,splits(a)))
    return r1,r2

def lifts3(s,L,stats):
    assert len(verify(s,L))==20
    ps=[pair(b,c)for a,b,c in s]
    assert len(basis(ps))==20
    e=Probe(ps)
    # Index the three nonzero functionals by their unique kernel point.
    fs={p:dual(next(x for x in L if x!=p),p)for p in L}
    sol={p:fiber(e,aff(s,f))for p,f in fs.items()}
    for p,(one,two)in sol.items():
        stats['rank1']+=len(one);stats['rank2']+=len(two)
    assert sum(bool(one)for one,two in sol.values())<=1
    def expand(p,q,z,w):
        # f_q(p)=1, f_p(q)=1. The two coordinates lift independently.
        return [(u^(p*(z>>i&1))^(q*(w>>i&1)),b,c)for i,(u,b,c)in enumerate(s)]
    for p,q in itertools.permutations(L,2):
        # First factors p,p,q
        for w,(b,c)in sol[p][0]:
            for z,ds in sol[q][1]:
                t=expand(p,q,z,w)+[(q,b,c)]
                for u,v in ds:
                    stats['double']+=1
                    yield t+[(p,*u),(p,*v)]
        if p>q:continue
        # First factors p,q,p+q. Rank-one affine fibers occur in at
        # most one functional, so some two can be taken of rank two.
        def partners(r):
            out=defaultdict(list)
            for z,ds in sol[r][1]:
                for u,v in ds:
                    out[u].append((z,v));out[v].append((z,u))
            return out
        a,b=partners(q),partners(p)
        for t in a.keys()&b.keys():
            for z,u in a[t]:
                for w,v in b[t]:
                    stats['triangle']+=1
                    yield expand(p,q,z,w)+[(p,*u),(q,*v),(p^q,*t)]

def check3(path,line=(1,10,11),dump=None):
    stats=Counter();unique=set()
    for data in Path(path).read_text(encoding='utf-8-sig').splitlines():
        v=list(map(int,data.split()))
        assert len(v)==60
        s=list(zip(v[::3],v[1::3],v[2::3]))
        stats['quotients']+=1
        for t in lifts3(s,line,stats):
            packed=struct.pack('<69H',*(x for term in sorted(t)for x in term))
            if packed in unique:continue
            unique.add(packed)
            out=[(a,b,tr(c))for a,b,c in t]
            assert not residual(out)
            assert all(max(Counter(v).values())<=2 for v in zip(*t))
            w=list(collisions(out))
            if w:
                print('W in',out,w,flush=True);raise RuntimeError('W hit')
    if dump:Path(dump).write_bytes(b''.join(sorted(unique)))
    stats['distinct']=len(unique)
    digest=sha256(b''.join(sorted(unique))).hexdigest()
    print('counts',dict(stats),'sorted SHA256',digest)
    return stats,digest
if __name__=='__main__':
    if len(sys.argv)==1:
        validate479();check3('projected479.txt')
    elif len(sys.argv)==2:check3(sys.argv[1])
    else:
        p,q=map(int,sys.argv[2:4]);check3(sys.argv[1],[p,q,p^q])

