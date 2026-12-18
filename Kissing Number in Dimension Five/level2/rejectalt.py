"""Recheck rejected dyadic Gram factors directly in rational arithmetic.

Frames use half sums. The coefficient order is empty, singleton,
then radial power (Chebyshev index) and angular copy. Singleton
normalization cancels the common scale of all the square roots.
"""
import itertools as it,sys,hashlib,gzip,json
from pathlib import Path
from math import prod,comb
from functools import lru_cache
from flint import fmpq as Q, fmpq_mat
from tomar_alt import zonals

def require(p,*which):
    if not p:raise ArithmeticError(which)
def dot(r,s):return sum(a*b for a,b in zip(r,s,strict=True))
def cheb(t,m):
    p=(4*t+1)/3
    u=[Q(1),p]
    while len(u)<=m:u.append(2*p*u[-1]-u[-2])
    return u[:m+1]
def columns(C,m,t):
    basis=cheb(t,m)
    return [dot(row,basis) for row in C]
def exact(f):
    raw=gzip.decompress(Path(f).read_bytes());digest=hashlib.sha256(raw).hexdigest()
    C=json.loads(raw)
    d1,d2=C['degrees']
    require(0<d1<=14 and d2>=d1,'degrees')
    require(C['status']=='rejected','status')
    Z,D=zonals()
    tags=sorted({(a,b) for a,b,i,j in Z if a+b<=d1})
    require([(a,b) for a,b,F in C['blocks']]==tags,'blocks')
    print('certificate',digest,d1,d2,flush=True)
    for name in ('left','right'):
        require(len(C[name])==4 and all(len(v)==4 and all(type(u) is int for u in v) for v in C[name]),'h factor')
    for a,b,F in C['blocks']:
        c=range(b%2,a-b+1,2)
        k=(a==0)+(b==0)+(1+(d2-a-b)//2)*len(c)
        require(len(F)==k and all(len(r)==k and all(type(u) is int for u in r) for r in F),'factor')
    @lru_cache(10000)
    def vector(a,b,n,t):
        F=C['blocks'][tags.index((a,b))][-1]
        if n==0:return {0:[r[0] for r in F]} if a==0 else {}
        if n==1:return {0:[r[int(a==0)] for r in F]} if b==0 else {}
        u=(a==0)+(b==0);e=(d2-a-b)//2
        c=range(b%2,a-b+1,2)
        return {q:columns([r[u+i::len(c)] for r in F],e,t) for i,q in enumerate(c)}
    @lru_cache(1000)
    def K(n,m,x,y,s,t,v,w):
        # Cross coordinates of the two pairs of half sums and differences.
        h=1+max(a+b for a,b in tags)
        vals=[(s+t+v+w)/4,(s+t-v-w)/4,(s-t+v-w)/4,(s-t-v+w)/4,
              (1+x)/2,(1-x)/2,(1+y)/2,(1-y)/2]
        R=[[z**i for i in range(h)] for z in vals]
        ans=Q(0)
        for a,b in tags:
            if (min(n,m)==0 and a>0) or (min(n,m)==1 and b>0):continue
            left=vector(a,b,n,x);right=vector(a,b,m,y)
            for i,r in left.items():
                for j,l in right.items():
                    z=Q(0)
                    for c,e,p in Z[a,b,i,j]:
                        u=Q(c.numerator,c.denominator)
                        for k,d in enumerate(e+p):
                            if d:u*=R[k][d]
                            if not u:break
                        z+=u
                    ans+=z*dot(r,l)
        return ans
    def test(k,L,d):
        require(d>0 and len(L)==comb(k,2),'Gram dimensions')
        G=[[Q(1)]*k for i in range(k)]
        for u,(i,j) in zip(L,it.combinations(range(k),2)):
            require(type(u) is int and -d<=u and 2*u<=d,'Gram range')
            G[i][j]=G[j][i]=Q(u,d)
        for b in range(2,k+1):
            for I in it.combinations(range(k),b):
                require(fmpq_mat([[G[i][j] for j in I] for i in I]).det()>=0,'minor')
        def call(I,J):
            a=I[0] if I else 0;b=I[-1] if I else 0
            c=J[0] if J else 0;r=J[-1] if J else 0
            return K(len(I),len(J),G[a][b],G[c][r],G[a][c],G[a][r],G[b][c],G[b][r])
        if k==1:return 2*call([], [0])+call([0],[0]),Q(0)
        if k==2:
            A=[0,1]
            y=2*(call([],A)+call([0],[1])+call([0],A)+call([1],A))+call(A,A)
        if k==3:
            y=2*sum(call([i],[j,l])+call([i,j],[i,l]) for i,j,l in [(0,1,2),(1,2,0),(2,0,1)])
        if k==4:
            y=2*sum(call([0,i],[j,l]) for i,j,l in [(1,2,3),(2,3,1),(3,1,2)])
        # Mobius inversion on the whole edge-square sum over a smaller code.
        W=Q(0)
        for r in range(2,k+1):
            for A in it.combinations(range(k),r):
                for i,j in it.combinations(A,2):
                    t=G[i][j]
                    p=columns(C['left'],3,t);q=columns(C['right'],3,t)
                    H=(1+t)*dot(p,p)+(1-2*t)*dot(q,q)
                    W+=(-1)**(k-r)*H*sum(G[i][z]-G[j][z] for z in A)**2
        return y,W
    scale=-test(1,[],1)[0]
    require(scale>0,'singleton normalization')
    val=sum(r[0]**2 for r in C['blocks'][0][-1])/scale
    require(42<val<43,'sub-43 objective')
    def report(n,v):
        t=int(v*10**12)
        require(t<v*10**12<t+1,'outward enclosure')
        print(n,t,t+1,'over 10^12',flush=True)
    report('objective',val)
    require(sorted(k for k,L,d in C['violations'])==[2,3,4],'tested unions')
    for k,d,L in C['violations']:
        y,b=test(k,L,d);r=(y+b)/scale
        require(r>Q(1,10**8),'no violation')
        report('union '+str(k),r)
    if digest in ('27c714d83d787da1ca7cb9bd7337db0cc391cb8c2d8eb26ebba401b19e3b5620',
                  '62f76c37cb98505f0c7edb27e3b727b8043e82d4de022d9da6635d30b7063905'):
        y,b=test(4,[1]*6,8)
        require(b==0 and y>0,'regular quadruple')
        report('regular 1/8',y/scale)
    print('PASS independent rejection at all union sizes')
if __name__=='__main__':exact(sys.argv[1])
