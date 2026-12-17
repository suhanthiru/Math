"""Integer arithmetic for a fixed-kernel separation by a family of rooted squares.
The numerical data can be compressed by the 'make' command. The proof
only uses the saved small integer file and the upper-kernel inputs.
"""
from fractions import Fraction as F
from math import prod
from itertools import combinations
from pathlib import Path
import sys,json,hashlib,gzip,zipfile,time
from flint import fmpz_mat
from degreeverify import matrix
import tomar_alt as t

HERE=Path(__file__).parent
def check(b,*why):
    if not b:raise ValueError(why)

def forms(d,full):
    for j in (range(1+d//3) if full>=2 else [0]):
        for parity in ((1,-1) if full else (-1,)):
            for g in (((0,0),(1,1)) if (d-3*j)%2==0 else ((0,1),(1,0))):
                r=(d-3*j-sum(g))//2
                U=[(x,a,b) for x in range(r+1) for a in range(r-x+1) for b in range(r-x-a+1)
                   if a>b or (a==b and parity>0)]
                if U:yield (j,parity,g),U

def kernels(obj,quiet=False):
    d=obj['d'];full=obj['full'];data=obj['atoms'];D=obj['D']
    check(d==8 and full in (0,1,2) and D==8,'specification')
    edges=[];L=0
    for h,X in data:
        check(type(h) is int and h>0 and len(X) in (3,6) and all(type(v) is int for v in X),'atoms')
        V=matrix([F(v,D) for v in X])
        G=[[int(x*D) for x in row] for row in V]
        k=len(G)
        for i,j in combinations(range(k),2):
            m,n=([l for l in range(k) if l!=i and l!=j]*2)[:2]
            s=G[i][j];u=G[i][m];v=G[j][m];a=G[i][n];b=G[j][n]
            c=(k-2)*h
            L+=c*(D-2*s)*s**4*(3*D+4*s)**2*(u-v)*(a-b)
            def proj(u,v,a,b,r):return (D*D-s*s)*r-D*(u*a+v*b)+s*(u*b+v*a)
            H=proj(u,v,a,b,G[m][n])
            A=proj(u,v,u,v,D)
            B=proj(a,b,a,b,D)
            edges.append((s,u,v,a,b,c,(1,H,3*H*H-A*B)))
    orders=[]
    for (ell,q,(l,r)),U in forms(d,full):
        V=[];W=[]
        for s,u,v,a,b,c,K in edges:
            C=c*K[ell]*(D+s)**l*(D-2*s)**r
            V.append([s**x*(u**i*v**j+q*u**j*v**i) for x,i,j in U])
            W.append([C*s**x*(a**i*b**j+q*a**j*b**i) for x,i,j in U])
        M=fmpz_mat(V).transpose()*fmpz_mat(W)
        B=M+M.transpose()
        orders.append(B.ncols())
        for i in range(1,B.ncols()+1):
            R=fmpz_mat([[B[x,y] for x in range(i)] for y in range(i)])
            if R.det()<=0:
                if not quiet:print('failed',ell,q,l,r,len(U),i)
                return False
    N=sum(h for h,_ in data)
    if not quiet:print('rows',len(data),'total',N,'block sizes',orders,'mean b(h0)',F(L,N*D**9),flush=True)
    return L<0
def make(src,path,out):
    import numpy as np
    Z=np.load(src);w=Z['w'];d=int(Z['d']);full=int(Z['full'])
    check(abs(w.sum()-1)<.01,'numerical mass')
    keep=None
    for floor in (1.e-4,1.e-5,1.e-6,1.e-7,1.e-8,1.e-9,1.e-10,1.e-11,1.e-13,0):
        v=np.where(w>floor,w,0)
        val=v@Z['R']
        A=[[round(float(a)*10**13),np.rint(8*x).astype(int).tolist()] for a,x in zip(v,list(Z['x3'])+list(Z['x4'])) if round(float(a)*10**13)>0]
        obj=dict(d=d,full=full,D=8,atoms=A,digest=hashlib.sha256(gzip.decompress(Path(path).read_bytes())).hexdigest())
        print('try',floor,len(A),'numerical',val,flush=True)
        if val>0 and kernels(obj,quiet=True):
            keep=obj
            break
    check(keep is not None,'rounding failed')
    Path(out).write_text(json.dumps(keep,separators=(',',':')),encoding='ascii')
    print('wrote',out)
def proof(path,src):
    data=Path(src).read_bytes()
    obj=json.loads(data)
    print('input',hashlib.sha256(data).hexdigest())
    check(obj['digest']==hashlib.sha256(gzip.decompress(Path(path).read_bytes())).hexdigest(),'kernel digest')
    check(kernels(obj),'Gram or block check')
    with zipfile.ZipFile(t.ARCHIVE) as z:
        tags={s[6:-4] for s in z.namelist() if s.startswith('dense_') and s.endswith('.txt')}
        t.load_delta(path,tags)
        scale,P3,P4,U=t.kernel(z,tags)
    D=obj['D']
    def homo(P):
        check(P.total_degree()<=20,'degree')
        return t.R.from_dict({tuple(m):int(c)*D**(20-sum(m)) for m,c in P.terms()})
    H={3:homo(P3),6:homo(P4)}
    a=0;N=0;weak=0
    for i,(h,X) in enumerate(obj['atoms']):
        a+=h*int(H[len(X)](*(X+[0]*(6-len(X)))))
        N+=h
        if (i+1)%100==0:t.out('rows',i+1)
    v=F(a,D**20*U*N)
    check(v>0,'kernel average')
    for q,label in ((v,'unscaled'),(scale*v,'normalized')):
        lo=q*10**15//1
        check(lo<q*10**15<lo+1,'strict')
        print(label,lo,lo+1,'over 10^15')
    print('PASS weighted obstruction at total degree',obj['d'],'full',obj['full'],flush=True)
if __name__=='__main__':
    if sys.argv[1]=='make':make(*sys.argv[2:])
    else:proof(*sys.argv[1:])
