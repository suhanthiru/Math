"""Exact point evaluations for REJECTED sub-43 numerical duals.
The objective and the singleton inequality hold after a positive rescaling.
At least one strictly positive residual at a legal Gram matrix refutes the
candidate. Nothing here checks nonpositivity on the continuum.
"""
import hashlib,gzip,json,sys,itertools as it,math
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'universal'))
from zones import read_data
from standalone import require,determinant

def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
def energy(B,x):
    return sum(dot(u,x)**2 for u in B)
def cheb(t,D,r):
    # Integer numerators of T_j((4t/D+1)/3), common denominator (3D)^r.
    a=4*t+D;b=3*D
    v=[1,a]
    for i in range(2,r+1):v.append(2*a*v[-1]-b*b*v[-2])
    return [u*b**(r-i) for i,u in enumerate(v[:r+1])]
def data(d1,d2):
    P=read_data(d1)
    blocks=[]
    for a,b in sorted({k[:2] for k in P}):
        ind=list(range(b%2,a-b+1,2))
        d=math.lcm(*(v.denominator for i in ind for j in ind if j<=i for v in P[a,b,i,j].values()))
        polys={}
        for i in ind:
            for j in ind:
                terms=[]
                for (h,k,l,m),v in P[a,b,max(i,j),min(i,j)].items():
                    if i<j:k,l=l,k
                    r=[a-i-h-l,b+i-k-m,a-j-h-k,b+j-l-m]
                    require(all(t>=0 and t%2==0 for t in r),'zonal exponent')
                    terms.append((int(v*d),(h,k,l,m)+tuple(t//2 for t in r)))
                polys[i,j]=terms
        r=(d2-a-b)//2
        basis=([(0,0,0)] if a==0 else [])+([(1,0,0)] if b==0 else [])+[(2,j,i) for j in range(r+1) for i in ind]
        blocks.append(((a,b),basis,r,polys,d))
    return blocks

def matrix(k,x,D):
    G=[[D]*k for _ in range(k)]
    for (i,j),t in zip(it.combinations(range(k),2),x,strict=True):
        require(type(t) is int and -D<=t and 2*t<=D,'angles')
        G[i][j]=G[j][i]=t
    for n in range(2,k+1):
        for I in it.combinations(range(k),n):
            require(determinant([[G[i][j] for j in I] for i in I])>=0,'inadmissible test Gram matrix')
    return G

def evaluate(C,blocks,k,x,D):
    G=matrix(k,x,D)
    sites=tuple(range(k))
    sets=[J for q in range(3) for J in it.combinations(sites,q)]
    unions=[(J,K) for J in sets for K in sets if len(set(J+K))==k]
    # The singleton is a doubled endpoint in the half-length convention.
    def pair(J):return (J[0],J[-1]) if J else (0,0)
    def arg(J):
        a,b=pair(J)
        return D if a==b else G[a][b]
    def cross(J,K):
        a,b=pair(J);c,d=pair(K)
        h,l,m,q=G[a][c],G[a][d],G[b][c],G[b][d]
        u,v=arg(J),arg(K)
        return (h+l+m+q,h+l-m-q,h-l+m-q,h-l-m+q,2*(D+u),2*(D-u),2*(D+v),2*(D-v))
    val=F(0)
    args={(J,K):cross(J,K) for J,K in unions}
    for (lam,basis,r,P,d),record in zip(blocks,C['blocks'],strict=True):
        a,b=lam
        require(record[:2]==[a,b],'block order')
        B=record[2]
        require(len(B)==len(basis) and all(len(row)==len(basis) and all(type(v) is int for v in row) for row in B),'factor shape')
        features={}
        for J in sets:
            T=cheb(arg(J),D,r)
            Z=defaultdict(lambda:[0]*len(B))
            for h,(m,p,i) in enumerate(basis):
                if len(J)==m:
                    for j,R in enumerate(B):Z[i][j]+=R[h]*T[p]
            features[J]=Z
        raw=0
        for (J,K),u in args.items():
            if not features[J] or not features[K]:continue
            powers=[[v**i for i in range(a+b+1)] for v in u]
            for i,l in features[J].items():
                for j,t in features[K].items():
                    coeff=dot(l,t)
                    if not coeff:continue
                    primitive=sum(c*math.prod(X[p] for X,p in zip(powers,e)) for c,e in P[i,j])
                    raw+=primitive*coeff
        val+=F(raw,(4*D)**(a+b)*(3*D)**(2*r)*d)
    # The two localizer factors, with no assumption about numerical
    # positive definiteness, give a nonnegative h by construction.
    edge=F(0)
    if k>=3:
        for i,j in it.combinations(sites,2):
            t=G[i][j]
            a=cheb(t,D,3)
            h=(D+t)*energy(C['left'],a)+(D-2*t)*energy(C['right'],a)
            v=[G[i][s]-G[j][s] for s in sites if s not in (i,j)]
            edge+=F(h*(v[0]**2 if k==3 else 2*v[0]*v[1]),D**3*(3*D)**6)
    return val,edge
def check(f):
    raw=gzip.decompress(Path(f).read_bytes())
    print('uncompressed digest',hashlib.sha256(raw).hexdigest())
    C=json.loads(raw)
    require(C['status']=='rejected','status')
    d1,d2=C['degrees']
    blocks=data(d1,d2)
    for name in ['left','right']:
        require(len(C[name])==4 and all(len(row)==4 and all(type(z) is int for z in row) for row in C[name]),'edge factor')
    F00=sum(row[0]**2 for row in C['blocks'][0][2])
    single,e=evaluate(C,blocks,1,[],1)
    require(e==0 and single<0,'singleton sign')
    objective=F00/(-single)
    print('scale to singleton -1, objective',objective,'=',float(objective))
    require(42<objective<43,'sub-43 candidate target')
    if hashlib.sha256(raw).hexdigest()=='62f76c37cb98505f0c7edb27e3b727b8043e82d4de022d9da6635d30b7063905':
        require(F(42763645,10**6)<objective<F(42763646,10**6),'quoted interval')
        intervals={2:(11476,11477),3:(11262,11263),4:(305990,305991)}
    elif hashlib.sha256(raw).hexdigest()=='27c714d83d787da1ca7cb9bd7337db0cc391cb8c2d8eb26ebba401b19e3b5620':
        require(F(42515299,10**6)<objective<F(42515300,10**6),'quoted interval')
        intervals={2:(297791,297792),3:(1137399,1137400),4:(2096874,2096875)}
    else:intervals={}
    for k,D,x in C['violations']:
        require(D>0,'denominator')
        z,g=evaluate(C,blocks,k,x,D)
        violation=(z+g)/(-single)
        print('size',k,'angles',x,'/',D,'kernel',float(z/(-single)),'edge term',float(g/(-single)),'sum',float(violation))
        require(violation>F(1,10**8),'violation too small')
        if intervals:
            lo,hi=intervals[k]
            require(lo<violation*10**8<hi,'quoted residual interval')
    require(sorted(r[0] for r in C['violations'])==[2,3,4],'test sizes')
    if intervals:
        v,b=evaluate(C,blocks,4,[1]*6,8)
        h={24:21262,28:331563}[d2]
        require(b==0 and h<v*10**9/(-single)<h+1,'regular 1/8')
        print('regular 1/8 quadruple, positive residual',float(v/(-single)))
    print('REJECTED. Exact positive residuals in all three Gram domains.')
if __name__=='__main__':check(sys.argv[1] if len(sys.argv)>1 else HERE/'rejected'/'trial1424.json.gz')
