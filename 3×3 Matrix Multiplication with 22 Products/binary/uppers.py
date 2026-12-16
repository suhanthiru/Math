"""Find small upper certificates over the binary field, verify on all 81
unit pairs, and record exact provenance for the quotient searches."""
from geo import *
import ast,json,sys
from itertools import combinations
DATA=Path(__file__).with_name('quotient_uppers')
def pivots(xs):
    piv={}
    for i,y in enumerate(xs):
        z=1<<i
        while y:
            j=y.bit_length()-1
            if j in piv:
                a,b=piv[j];y^=a;z^=b
            else:
                piv[j]=y,z;break
    return piv
def solve(piv,y):
    z=0
    while y:
        j=y.bit_length()-1
        if j not in piv:return None
        a,b=piv[j];y^=a;z^=b
    return z
@lru_cache(None)
def table_rows():
    return list(tab())
def check(recs):
    rows=table_rows()
    for i,s in sorted(recs.items()):
        i=int(i);_,lb,b=rows[i];u=set(span(b))
        assert len(s)>=lb
        assert all(0<a<512 and a not in u and 0<v<512 and 0<w<512 for a,v,w in s)
        for y,z in product(range(9),repeat=2):
            goal=1<<(3*(z%3)+y//3) if y%3==z//3 else 0
            for a,v,w in s:
                if (v>>y)&(w>>z)&1:goal^=a
            assert goal in u,(i,y,z,goal)
def linear(i):
    """Span the dual slice space by at most six rank-one 3x3 matrices."""
    s=table_rows()[i][2];b=perp(s)
    p=[x for x in range(1,512) if rank(x)==1]
    from_vec={v:next((x,y)for x in range(1,8)for y in range(1,8) if v==sum(y<<(3*j)for j in bits(x)))for v in p}
    for t in range(7-len(b)):
        for e in combinations(p,t):
            space=set(span(b+e));vectors=[v for v in p if v in space]
            r=[vectors[z.bit_length()-1] for _,z in pivots(vectors).values()]
            if len(r)<len(b)+t:continue
            piv=pivots(r)
            a=[solve(piv,v)for v in b]
            terms=[]
            for j,v in enumerate(r):
                goal=sum((x>>j&1)<<k for k,x in enumerate(a))
                if goal==0:continue
                h=next(x for x in range(1,512)if sum(dot(x,w)<<k for k,w in enumerate(b))==goal)
                u,y=from_vec[v]
                for k in range(3):
                    terms.append([h,sum(1<<(3*j+k)for j in bits(y)),u<<(3*k)])
            return terms
def models(path,kind):
    for line in Path(path).read_text().splitlines():
        if '[' not in line:continue
        if kind=='small' and not line.startswith('model '):continue
        if kind=='sat' and not line[0].isdigit():continue
        lab=int(line.split()[1])if kind=='small'else int(Path(path).stem[1:])
        yield lab,ast.literal_eval(line[line.index('['):])
def build():
    rec={}
    for i in [210,240,241,288,305,337,340,363,375,399,400,403,405,409,452,467,468,477,484,491]:
        t=linear(i)
        if t:check({i:t});rec[i]=t
    for p,k in [('scout.log','small'),('middle.log','small'),('c482.sat','sat'),('c483.sat','sat')]:
        for i,s in models(p,k):
            check({i:s})
            if len(s)<len(rec.get(i,[0]*100)):rec[i]=s
    rec[484]=json.loads(Path('upper484.json').read_text())['terms']
    rec[491]=json.loads(Path('upper491.json').read_text())['terms']
    check(rec)
    DATA.mkdir(exist_ok=True)
    for i,t in rec.items():
        (DATA/f'{i}.json').write_text(json.dumps(t)+'\n',encoding='ascii')
if __name__=='__main__':
    if '--build'in sys.argv:build()
    s={int(p.stem):json.loads(p.read_text())for p in DATA.glob('*.json')}
    check(s);print({i:len(t)for i,t in sorted(s.items())})



