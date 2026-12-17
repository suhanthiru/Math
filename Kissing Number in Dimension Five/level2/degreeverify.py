"""Replay a lower-degree obstruction by inclusion-exclusion and interpolation.
Run independently of cutdegree.py, impactexact.py and degreeexact.py.
"""
from fractions import Fraction as F
from itertools import combinations,permutations
from math import prod,lcm
from pathlib import Path
from hashlib import sha256
import sys,zipfile,gzip,json
import tomar_alt as t

def matrix(row):
    k={3:3,6:4}[len(row)]
    G=[[F(1)]*k for x in range(k)]
    for (a,b),v in zip(combinations(range(k),2),row):
        if not -1<=v<=F(1,2):raise ValueError('domain')
        G[a][b]=G[b][a]=v
    for m in range(1,k+1):
        for I in combinations(range(k),m):
            D=sum((-1)**sum(i>j for i,j in combinations(p,2))*prod(G[i][j] for i,j in zip(I,p))
                  for p in permutations(I))
            if D<0:raise ValueError('minor')
    return G
def score(row,h):
    if len(row)==1:
        x,=row
        if not -1<=x<=F(1,2):raise ValueError('test')
        return -h(x)
    G=matrix(row);k=len(G)
    z=F(0)
    for m in range(3,k+1):
        for S in combinations(range(k),m):
            t={i:sum(G[i][j] for j in S) for i in S}
            z+=(-1)**(k-m)*sum(h(G[i][j])*(t[i]-t[j])**2 for i,j in combinations(S,2))
    return z
def evalrow(P,row):
    D=lcm(*(v.denominator for v in row))
    if P.total_degree()>20:raise ValueError('degree')
    H=[[int(D*v)**j for j in range(21)] for v in row+[F(0)]*(6-len(row))]
    Q=[D**j for j in range(21)]
    return F(sum(int(c)*Q[20-sum(m)]*prod(h[j] for h,j in zip(H,m)) for m,c in P.terms()),Q[-1])
def verify(path,source):
    data=json.loads(Path(source).read_bytes())
    if sha256(gzip.decompress(Path(path).read_bytes())).hexdigest()!=data['digest']:raise ValueError('sha')
    d=data['deg'];X=[list(map(F,r)) for r in data['data']];w=list(map(F,data['weights']))
    if not 0<=d<=20 or min(w)<=0 or len(X)!=len(w):raise ValueError('rows')
    if sum(q for A,q in zip(X,w) if len(A)>1)!=1:raise ValueError('mass')
    def mean(h):return sum(q*score(A,h) for A,q in zip(X,w))
    for i in range(d+1):
        if mean(lambda x:(1+x)**i*(1-2*x)**(d-i))!=0:raise ValueError('basis')
    print('all homogeneous tests zero',d+1,flush=True)
    h=lambda x:(1-2*x)*x**4*(3+4*x)**2
    print('score on h0 minus sign terms',mean(h),flush=True)
    with zipfile.ZipFile(t.ARCHIVE) as z:
        tags={s[6:-4] for s in z.namelist() if s.startswith('dense_') and s.endswith('.txt')}
        t.load_delta(path,tags)
        alpha,P3,P4,U=t.kernel(z,tags)
    e=F((1<<216)+t.EDGE,1<<256)
    R=F(0)
    for A,q in zip(X,w):
        if len(A)==1:continue
        v=evalrow(P3 if len(A)==3 else P4,A)/U
        if not v+e*score(A,h)<0:raise ValueError('reference sign')
        print('kernel',float(v),'with h0',float(v+e*score(A,h)),flush=True)
        R+=q*v
    if R<=0:raise ValueError('weighted sign')
    if Path(source).name=='signed14.json':
        L7=mean(lambda x:x**7)
        if L7!=F(116210184777225,29393491108708352) or R*alpha<=F('0.000083136')*L7:
            raise ValueError('leading coefficient')
        print('leading coefficient strictly below -83136/10^9',float(-R*alpha/L7))
        if [q*12558254257871 for q in w]!=[617393779695,2806449431040,484765206912,160186182240,3423118298880,825164879616,4094031712320,147144767168]:
            raise ValueError('weights')
    for label,a in [('unscaled',R),('normalized',R*alpha)]:
        z=a*10**15//1
        if not z<a*10**15<z+1:raise ValueError('bounds')
        print(label,z,z+1,'over 10^15',float(a),flush=True)
    print('PASS strict separation d',d,'Gram rows',sum(len(A)>1 for A in X),
          'sign constraints',sum(len(A)==1 for A in X))
if __name__=='__main__':verify(*sys.argv[1:])
