"""Direct exact verification of an admissible row at a frozen upper kernel.

Raw normalization holds, before the common positive scale alpha.  This
script will not accept a point unless the unchanged kernel violates the
four-site sign when the extra scalar term is removed.
"""
from fractions import Fraction as F
from itertools import combinations,product
from math import lcm,prod
from pathlib import Path
from hashlib import sha256
import sys,zipfile,gzip,json
import audit,tomar
from gridcheck import psd

E=list(combinations(range(4),2))
def load(path):
    with zipfile.ZipFile(tomar.DEFAULT) as z:
        bits,tags=tomar.info(z)
        m=audit.Move(path,tags)
        blocks={}
        for tag in tags:
            if not tag.startswith('sos'):
                a,b=map(int,tag.split('_'))
                A,g=m.setup(z,tag,False)
                if g!=1:raise ValueError('unexpected transform')
                blocks[a,b]=A
    P=tomar.read_data(14)
    C=lcm(*(t.denominator for h in P.values() for t in h.values()))
    pol={}
    for (a,b),A in blocks.items():
        keys=range(b%2,a-b+1,2)
        for i,j in product(keys,repeat=2):
            pol[a,b,i,j]=[(int(c*C),x+y) for c,x,y in tomar.zone_data(P,a,b,i,j)]
    return blocks,pol,C,F(m.change+(1<<216),1<<256)
def gram(L,D):
    if not(len(L)==6 and type(D) is int and D>0 and all(type(v) is int and -D<=v and v*2<=D for v in L)):return None
    G=[[D]*4 for _ in range(4)]
    for x,(i,j) in zip(L,E):G[i][j]=G[j][i]=x
    return G if psd(G) else None
def positions(u,v):
    return u+v,u-v
def direct(kernel,L,D):
    G=gram(L,D)
    if G is None:raise ValueError('inadmissible Gram')
    blocks,pol,C,eta=kernel
    raw=0
    for j,k,r in [(1,2,3),(2,1,3),(3,1,2)]:
        a,b,c,d=G[0][k],G[0][r],G[j][k],G[j][r]
        t,u=G[0][j],G[k][r]
        X=(a+b+c+d,a+b-c-d,a-b+c-d,a-b-c+d,2*(D+t),2*(D-t),2*(D+u),2*(D-u))
        P=[[v**h for h in range(15)] for v in X]
        H={key:sum(c*prod(P[i][j] for i,j in enumerate(expo)) for c,expo in poly) for key,poly in pol.items()}
        for (a,b),M in blocks.items():
            basis=list(product(range((20-a-b)//2+1),range(b%2,a-b+1,2)))
            cut=len(M)-len(basis)
            for i,(p,m) in enumerate(basis,cut):
                for h,(q,n) in enumerate(basis,cut):
                    raw+=2*M[i][h]*H[a,b,m,n]*t**p*u**q*D**(20-a-b-p-q)
    R=F(raw,D**20*C*(1<<256))
    B=0
    for i,j in E:
        m,n={0,1,2,3}-{i,j}
        w=G[i][j]
        B+=2*(D-2*w)*w**4*(3*D+4*w)**2*(G[i][m]-G[j][m])*(G[i][n]-G[j][n])
    return R,F(B,D**9),eta
def run(path,row):
    c=json.loads(Path(row).read_bytes())
    if sha256(gzip.decompress(Path(path).read_bytes())).hexdigest()!=c['digest']:raise ValueError('digest')
    R,B,eta=direct(load(path),c['L'],c['D'])
    print('row',c['L'],c['D'],'raw',R,'B',B,'eta',eta)
    print('before',float(R),'after',float(R+eta*B),flush=True)
    if not (R>0 and B<0 and R+eta*B<0):raise ValueError('no separation')
    print('PASS fixed kernel needs an extra term')
if __name__=='__main__':run(*sys.argv[1:])
