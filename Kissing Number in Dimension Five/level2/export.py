"""Export dyadic inputs to the published integer checker; independently recompute B
by inclusion-exclusion on full-set scores using a common denominator.
"""
from atoms import *
import itertools,sys
from fractions import Fraction

def scaled(a):
    p,d=float(a).as_integer_ratio()
    return p,d.bit_length()-1

def gcdscale(a):
    return max(scaled(v)[1] for v in a)
def lift(a,b):
    p,q=scaled(a)
    return p<<(b-q)

def score(n,u,Q):
    D=1<<Q
    g=[[D for j in range(n)] for i in range(n)]
    for (i,j),x in zip(combinations(range(n),2),u):g[i][j]=g[j][i]=x
    def f(J):
        row=[sum(g[i][j] for j in J) for i in range(n)]
        return sum((D-2*g[i][j])*g[i][j]**4*(3*D+4*g[i][j])**2*(row[i]-row[j])**2 for i,j in combinations(J,2))
    return sum((-1)**(n-k)*f(S) for k in range(3,n+1) for S in combinations(range(n),k))
def convert(xs,w,d1,d2,fn):
    bits=max(gcdscale(x.flat) for x in xs[1:])
    zbits=gcdscale(w)
    wnum=[lift(x,zbits) for x in w]
    assert min(wnum)>=0
    records=[]
    psum=[0]*5
    for k,X in enumerate(xs[1:],2):
        for row in X:
            z=wnum[len(records)+1]
            u=[lift(r,bits) for r in row]
            records.append([k,u,z])
            if k>2:psum[k]+=z*score(k,u,bits)
    assert len(records)+1==len(w)
    D=1<<(9*bits+zbits)
    print('N',Fraction(wnum[0],1<<zbits),float(w[0]))
    print('B3',psum[3]/D,'B4',psum[4]/D,'total',sum(psum)/D)
    print('B exact',Fraction(sum(psum),D))
    table=dict(d1=d1,d2=d2,Q=bits,ZQ=zbits,Nnum=wnum[0],atoms=records)
    raw=json.dumps(table,separators=(',',':')).encode('ascii')
    Path(fn).write_bytes(raw)
    print('table',len(records)+1,bits,zbits,hashlib.sha256(raw).hexdigest())
    return sum(psum)
def zonals():
    out=BASE/'scratch'/'pol'
    out.mkdir(exist_ok=True)
    count=0
    with tarfile.open(BASE.parent/'universal'/'zonal_5.tgz') as z:
        for m in z:
            if m.isfile() and m.name.endswith('.txt'):
                name=m.name.split('/')[-1]
                assert name.startswith("pol-5-2-") and '\\' not in name
                b=z.extractfile(m).read()
                if not (out/name).is_file() or (out/name).read_bytes()!=b:(out/name).write_bytes(b)
                count+=1
    if count!=1115:raise ValueError(count)
if __name__=='__main__':
    f,d1,d2,name=sys.argv[1:5]
    if f=='1418':xs,w=published()
    else:
        with np.load(f,allow_pickle=False) as a:xs=[np.empty((1,0)),a['x2'],a['x3'],a['x4']];w=a['w']
    b=convert(xs,w,int(d1),int(d2),name)
    if b<0:raise ArithmeticError('negative B')
    zonals()
