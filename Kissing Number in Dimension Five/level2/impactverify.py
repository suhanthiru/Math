"""Second, polynomial-based verification of a single admissible 4-site row."""
from fractions import Fraction as F
from math import prod
from itertools import permutations,combinations
from pathlib import Path
import zipfile,json,sys,gzip,hashlib
import tomar_alt as t
def det(G):
    s=len(G)
    return sum((-1)**sum(x>y for x,y in combinations(p,2))*prod(G[i][j] for i,j in enumerate(p)) for p in permutations(range(s)))
def run(file,row):
    r=json.loads(Path(row).read_bytes())
    if hashlib.sha256(gzip.decompress(Path(file).read_bytes())).hexdigest()!=r['digest']:raise ValueError('digest')
    D=r['D']
    if not (type(D) is int and D>0 and len(r['L'])==6):raise ValueError('format')
    G=[[F(1)]*4 for _ in range(4)]
    for (i,j),h in zip(combinations(range(4),2),r['L']):
        if not (type(h) is int and -D<=h and h*2<=D):raise ValueError('angle')
        G[i][j]=G[j][i]=F(h,D)
    for k in range(1,5):
        for S in combinations(range(4),k):
            if det([[G[i][j] for i in S] for j in S])<0:raise ValueError('minor')
    with zipfile.ZipFile(t.ARCHIVE) as z:
        tags={s[6:-4] for s in z.namelist() if s.startswith('dense_') and s.endswith('.txt')}
        t.load_delta(file,tags)
        alpha,P3,P,U=t.kernel(z,tags)
    def row(P):
        if P.total_degree()>20:raise ValueError('degree')
        H=[[w**k for k in range(21)] for w in r['L']]
        Q=[D**k for k in range(21)]
        return F(sum(int(c)*Q[20-sum(m)]*prod(h[u] for h,u in zip(H,m)) for m,c in P.terms()),Q[-1])
    def B(S):
        s={u:sum(G[u][v] for v in S) for u in S}
        return sum((1-2*G[i][j])*G[i][j]**4*(3+4*G[i][j])**2*(s[i]-s[j])**2 for i,j in combinations(S,2))
    b=sum((-1)**k*B(S) for k in range(2,5) for S in combinations(range(4),k))
    if b!=row(t.edge_form(4)):raise ValueError('delta')
    value=alpha*row(P)/U
    eta=alpha*F((1<<216)+t.EDGE,1<<256)
    if not (b<0 and value>0 and value+eta*b<0):raise ValueError('same kernel signs')
    print('PASS strict change of sign. b',b,'used eta',float(eta))
    for name,h in [('raw',value/alpha),('normalized',value),('normalized after',value+eta*b),
                   ('min eta',-value/b),('retained fraction',-value/(b*eta))]:
        a=round(h*10**15)
        if not a-1<h*10**15<a+1:raise ValueError('bounds')
        print(name,h,'strictly between',a-1,a+1,'over 10^15',float(h),flush=True)
if __name__=='__main__':run(*sys.argv[1:])
