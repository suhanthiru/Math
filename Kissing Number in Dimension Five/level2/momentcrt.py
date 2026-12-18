"""Independent integer replay of unrestricted-cardinality tables.

Generate raw moment sums of six variables, by modular multiplication in
16 parallel Montgomery lanes. Reconstruct by CRT before any kernel definition
enters. Substitute these exact integers in the frame polynomials. Use only
integer arithmetic for every leading minor. Run e.g.:
python level2/momentcrt.py 2222 3 --test
"""
from itertools import combinations_with_replacement,combinations,product
from collections import Counter,defaultdict
from functools import lru_cache
from math import lcm,prod,comb
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
import json,gzip,argparse,time,hashlib
import numpy as np
import gridcheck as gc
from flint import fmpz_mat
BASE=Path(__file__).resolve().parent
ZERO=(0,0,0)
START=time.perf_counter()
def log(*a):print(round(time.perf_counter()-START,1),*a,flush=True)
def need(b,*s):
    if not b:raise ArithmeticError(s)
def atoms(W):
    D=1<<W['Q'];Z=1<<W['ZQ'];m=defaultdict(Counter)
    r=[(0,[],Z),(1,[],W['Nnum'])]+W['atoms']
    for k,X,z in r:
        need(k in range(5) and len(X)==comb(k,2) and type(z) is int and z>=0,'format')
        if z==0:continue
        G=[[D]*k for _ in range(k)]
        for (i,j),v in zip(combinations(range(k),2),X,strict=True):
            need(type(v) is int and -D<=v and 2*v<=D,'range')
            G[i][j]=G[j][i]=v
        need(gc.psd(G),'Gram')
        P=[p for i in range(3) for p in combinations(range(k),i)]
        for s,t in combinations_with_replacement(P,2):
            if len(set(s+t))<k:continue
            a,b=len(s),len(t)
            i,j=(s[0],s[-1]) if a else (0,0)
            l,h=(t[0],t[-1]) if b else (0,0)
            u=G[i][j] if a==2 else D;v=G[l][h] if b==2 else D
            x,y,r0,w=(G[i][l],G[i][h],G[j][l],G[j][h]) if a else (0,0,0,0)
            g=(u,v,x+y+r0+w,x+y-r0-w,x-y+r0-w,x-y-r0+w)
            m[a,b][g]+=z*(1 if s==t else 2)
    return m

def steps(a,b,d,angular=None):
    # Radical powers u,v and plus-plus product form one factor, the
    # remaining three cross products form the other. The signs under
    # two endpoint interchanges constrain their three exponents.
    def triples():
        for i in range(d+1):
            for j in range(i+1):
                for k in range(i+1-j):
                    yield (j,k,i-j-k)
    def fits(l,r):
        if angular is None:return True
        # Cross degree c uses c slots on each side. Each radial
        # power consumes two slots on its own side. Traces cannot
        # increase the slot count or create additional cross slots.
        c=l[2]+sum(r)
        return c<=angular and 2*max(l[:2])+c<=d
    L=[(i,j,k) for i,j,k in triples() if (a==2 or i==0) and (b==2 or j==0) and (a>0 or k==0)
                                      and fits((i,j,k),(0,0,0))]
    R=[(i,j,k) for i,j,k in triples() if i%2==j%2==k%2 and
                (a==2 or i+k==0) and (b==2 or j+k==0) and (a>0 or j==0)
                and fits((0,0,0),(i,j,k))]
    nodes=[];where={}
    def mon(ids):
        if not ids:return 0
        if len(ids)==1:return ids[0]
        if ids not in where:
            l=mon(ids[:-1]);r=ids[-1]
            where[ids]=len(nodes)+11;nodes.append((l,r))
        return where[ids]
    def address(seq,q):
        return [mon(tuple(i+q for i,r in enumerate(h) for _ in range(r))) for h in seq]
    U=address(L,1);V=address(R,4)
    targets=[];key=[]
    for j,r in enumerate(R):
        n=d-sum(r)
        for i,l in enumerate(L):
            if sum(l)>n:break
            if not fits(l,r):continue
            key.append(l+r)
            targets.append((j,U[i]))
    return (key,np.asarray(nodes,np.uint32).reshape((-1,2)),np.arange(len(V)+1,dtype=np.uint32),
            np.array(V,np.uint32),np.array(targets,np.uint32))
def scalar(rows,e):
    return sum(w*prod(a**p for a,p in zip(x,e)) for x,w in rows)
def runCRT(s,data,d,D,nt,test=False,angular=None):
    a,b=s
    keys,nodes,off,where,targ=steps(a,b,d,angular)
    rows=list(data.items())
    need(rows and max(abs(v) for k,z in rows for v in k)<=4*D,'moment inputs')
    mass=sum(data.values());bound=mass*(4*D)**d
    moduli=gc.primes(bound)
    log('moments',s,len(keys),'rows',len(rows),'moduli',len(moduli),'ops',len(nodes))
    lib=gc.compiled()
    keep=[]
    for r in range(0,len(moduli),16):
        P=moduli[r:r+16]
        if a==b==2:gc.lanes(lib,P)
        pi=gc.parameters(P)
        coeff=gc.convert([1]*len(where),P)
        def batch(R):
            vals=[v for x,z in R for v in (1,)+x+(1,1,1,1,z)]
            A=gc.convert(vals,P)
            Y=np.empty((len(targ),16),np.uint16)
            lib.sum_grid(len(R),len(nodes),len(where),len(targ),len(where),
                       *gc.pointers(pi,A,nodes,off,coeff,where,targ,Y))
            return Y
        width=max(1024,(len(rows)+2*nt-1)//(2*nt))
        S=np.zeros((len(keys),16),np.int64)
        with ThreadPoolExecutor(nt) as pool:
            for y in pool.map(batch,[rows[i:i+width] for i in range(0,len(rows),width)]):
                S+=y
        keep.append((S%np.array(P,np.int64)).astype(np.uint16))
        if a==b==2:log(s,'batch',r//16+1,'of',len(moduli)//16)
    dec=gc.crt_state(moduli)
    M={key:dec(z) for key,z in zip(keys,np.hstack(keep).tolist(),strict=True)}
    need(M[(0,)*6]==mass and all(abs(n)<=mass*(4*D)**sum(k) for k,n in M.items()),'moment bound')
    if test:
        for k,v in M.items():need(scalar(rows,k)==v,('direct moments',s,k))
    else:
        for k in [keys[0],keys[-1],keys[len(keys)//2]]:
            need(scalar(rows,k)==M[k],('sample moment',s,k))
    return M
def extensions(lo,hi):
    from highzones import degree
    for n in range(lo,hi+1):
        groups=defaultdict(dict)
        for (a,b,i,j),g in degree(n):
            q=groups[a,b]
            q[i,j]=g
            if i!=j:q[j,i]={(x,z,y,t):v for (x,y,z,t),v in g.items()}
        for (a,b),q in groups.items():
            keys=list(range(b%2,a-b+1,2));den=1
            for poly in q.values():den=lcm(den,*(c.denominator for c in poly.values()))
            need(sorted(q)==list(product(keys,repeat=2)),'complete block')
            res={}
            for (i,j),g in q.items():
                H=[]
                for (x,y,z,t),v in g.items():
                    r=(a-i-x-z,b+i-y-t,a-j-x-y,b+j-z-t)
                    need(all(e>=0 and e%2==0 for e in r),'homogeneity')
                    H.append((int(v*den),(x,y,z,t,*(e//2 for e in r))))
                res[i,j]=H
            yield (a,b),keys,res
def matrix(lam,keys,poly,d,Q0,T):
    a,b=lam;limit=(d-a-b)//2
    bases=([(0,0,0)] if a==0 else [])+([(1,0,0)] if b==0 else [])
    bases.extend((2,j,k) for j,k in product(range(limit+1),keys))
    n=len(bases)
    A=[[0]*n for i in range(n)]
    for (side1,side2),M in T.items():
        I=[(p,j,k) for p,(side,j,k) in enumerate(bases) if side==side1]
        J=[(p,j,k) for p,(side,j,k) in enumerate(bases) if side==side2]
        if not I or not J:continue
        # Multiplication by 2(D+u), 2(D-u), 2(D+v), 2(D-v).
        @lru_cache(100000)
        def shift(i,j,x,y,z,w,g,h,k,l):
            if g:
                u=shift(i,j,x,y,z,w,g-1,h,k,l)
                v=shift(i+1,j,x,y,z,w,g-1,h,k,l)
            elif h:
                u=shift(i,j,x,y,z,w,0,h-1,k,l)
                v=-shift(i+1,j,x,y,z,w,0,h-1,k,l)
            elif k:
                u=shift(i,j,x,y,z,w,0,0,k-1,l)
                v=shift(i,j+1,x,y,z,w,0,0,k-1,l)
            elif l:
                u=shift(i,j,x,y,z,w,0,0,0,l-1)
                v=-shift(i,j+1,x,y,z,w,0,0,0,l-1)
            else:
                if side1<2 and (y or w) or side2<2 and (z or w):return 0
                need(y%2==z%2==w%2 and i+j+x+y+z+w<=d,'parity or total degree')
                p=i if side1==2 else 0
                q=j if side2==2 else 0
                return M[p,q,x,y,z,w]<<(Q0*(i+j-p-q))
            return ((u<<Q0)+v)*2
        for p,i,k in I:
            for q,j,l in J:
                z=sum(c*shift(i,j,*e) for c,e in poly[k,l])
                z<<=Q0*(2*limit-i-j)
                A[p][q]+=z
                A[q][p]+=z
        shift.cache_clear()
    return A

def leading(M):
    from flint import fmpz
    A=[list(map(fmpz,row)) for row in M]
    prev=fmpz(1)
    for i,b in enumerate(A):
        h=b[i]
        need(h>0,'nonpositive minor',i)
        for j in range(i+1,len(A)):
            u=b[j];r=A[j]
            for k in range(j,len(A)):
                v,rem=divmod(h*r[k]-u*b[k],prev)
                need(not rem,'nonexact division')
                r[k]=v
        prev=h
def run(name,nt,test=False,allpowers=False):
    raw=gzip.decompress((BASE/'certificates'/(name+'.json.gz')).read_bytes())
    W=json.loads(raw)
    d1,d2=W['d1'],W['d2']
    need((d1,d2)==(int(name[:2]),int(name[2:4])),'degrees')
    log('file',sha256(raw).hexdigest(),'degrees',d1,d2,'N',Q(W['Nnum'],1<<W['ZQ']))
    if test:
        W['atoms']=[next(a for a in W['atoms'] if a[0]==k and a[2]>0) for k in (2,3,4)]
    D=1<<W['Q']
    T={g:runCRT(g,t,d2,D,nt,test,None if allpowers else d1) for g,t in sorted(atoms(W).items())}
    log('all integers reconstructed',sum(map(len,T.values())))
    pieces={}
    def check_block(data):
        for lam,I,P in data:
            A=matrix(lam,I,P,d2,W['Q'],T)
            if not test:leading(A)
            pieces[lam]=repr((lam,A)).encode()
            if len(pieces)%10==0:log('blocks done',len(pieces))
    check_block(gc.read_zone(min(18,d1)))
    if d1>18:check_block(extensions(19,d1))
    need(len(pieces)==sum(1 for a in range(d1+1) for b in range(min(a,d1-a)+1) if a!=b or b%2==0),'coverage')
    log('matrix hash',sha256(b''.join(pieces[x] for x in sorted(pieces))).hexdigest())
    if not test:log('PASS exact integer leading minors',len(pieces))
    else:log('PASS raw scalar moment tests')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('name')
    p.add_argument('threads',type=int,nargs='?',default=2)
    p.add_argument('--test',action='store_true')
    p.add_argument('--allpowers',action='store_true',help='also reconstruct unused powers')
    o=p.parse_args()
    run(o.name,o.threads,o.test,o.allpowers)
