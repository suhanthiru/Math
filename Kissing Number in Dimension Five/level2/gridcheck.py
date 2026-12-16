"""Independent exact integer replay of fixed-cardinality kernels on a dyadic grid.

Uses Tomar's published text files directly. No floating-point kernel input,
normalization, or pivots. Run with --test for a scalar-integer cross check.
The fast lane arithmetic requires x86-64 AVX2. The signed reconstruction
bound is computed separately from the residue evaluator.
"""
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from pathlib import Path
from math import prod, gcd, isqrt, lcm
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
import argparse, ctypes, hashlib, math, random, tarfile, time
import numpy as np

BASE=Path(__file__).resolve().parent
ZONAL='4f51a18c0d7f731861eb80443ba5e2d93a2cfb1d3692f173f4d2476111b7b824'
def check(ok,why):
    if not ok:raise ArithmeticError(why)
def compiled():
    lib=ctypes.CDLL(str(BASE/'scratch'/'gridcheck.dll'))
    lib.residue_test.argtypes=[ctypes.c_size_t]+[ctypes.c_void_p]*4
    lib.residue_test.restype=None
    lib.sum_grid.argtypes=[ctypes.c_size_t]*5+[ctypes.c_void_p]*8
    lib.sum_grid.restype=None
    return lib

def check_pd(Y):
    A=[list(r) for r in Y]
    p=1
    for i in range(len(A)):
        d=A[i][i]
        if d<=0:return False
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                a,b=divmod(A[j][k]*d-A[j][i]*A[i][k],p)
                check(b==0,'inexact Bareiss quotient')
                A[j][k]=a
        p=d
    return True

def psd(G):
    A=[r[:] for r in G]
    while A:
        h=A[0]
        if h[0]<0:return False
        if h[0]==0:
            if any(h):return False
            A=[r[1:] for r in A[1:]]
        else:
            A=[[h[0]*x-r[0]*y for x,y in zip(r[1:],h[1:])] for r in A[1:]]
    return True
def exact_array(x):
    check(x.dtype==np.float64 and np.isfinite(x).all(),'binary64 input')
    data=[float(t).as_integer_ratio() for t in x.flat]
    d=max(q for v,q in data)
    return d,[v*(d//q) for v,q in data]
def records(file):
    with np.load(file,allow_pickle=False) as a:
        X=a['x4'];w=a['w']
        check(a['N'].shape==() and a['N']==43,'cardinality')
    check(X.shape==(len(w),6) and w.ndim==1 and min(w)>0,'shape and sign')
    D,Z=exact_array(X)
    Q,m=exact_array(w)
    check(D<=2**32,'designed for small grids')
    return D,[Z[i:i+6] for i in range(0,len(Z),6)],m

def groups(D,X,m,N=43):
    """Collect the ordered pair-pair terms up to transpose.
    A final M+M^T makes the orientation irrelevant.
    """
    E=list(combinations(range(4),2))
    rules=[]
    for I,J in combinations_with_replacement(E,2):
        s=len(set(I+J))
        w={2:2,3:2*(N-2),4:2*(N-2)*(N-3)}[s]
        rules.append((*I,*J,w))
    total=Counter()
    for row,b in zip(X,m,strict=True):
        G=[[D]*4 for _ in range(4)]
        for (i,j),z in zip(E,row,strict=True):
            check(-D<=z and 2*z<=D,'angle range')
            G[i][j]=G[j][i]=z
        check(psd(G),'non-PSD Gram')
        for i,j,k,l,f in rules:
            key=(G[i][j],G[k][l],G[i][k],G[i][l],G[j][k],G[j][l])
            total[key]+=b*f
    check(sum(total.values())==sum(m)*(12+24*(N-2)+6*(N-2)*(N-3)),'incidence total')
    return total
def unpack(key,w,D):
    u,v,a,b,c,d=key
    return (1,u,v,a+b+c+d,a+b-c-d,a-b+c-d,a-b-c+d,2*(D+u),2*(D-u),2*(D+v),2*(D-v),w)

def read_zone(d1):
    archive=BASE.parent/'universal'/'zonal_5.tgz'
    check(hashlib.sha256(archive.read_bytes()).hexdigest()==ZONAL,'archive hash')
    with tarfile.open(archive) as z:
        files={Path(m.name).name:z.extractfile(m).read() for m in z if m.isfile()}
        for i in range(d1+1):
            for j in range(min(i,d1-i)+1):
                keys=list(range(j%2,i-j+1,2))
                if not keys:continue
                allpolys={};den=1
                for a in keys:
                    for b in keys:
                        name=f'pol-5-2-[{i}, {j}]-{max(a,b)}-{min(a,b)}.txt'
                        terms=[]
                        for line in files[name].decode().splitlines():
                            if not line.strip():continue
                            *powers,f=line.split()
                            c=Fraction(f.replace('//','/'))
                            x,y,p,q=map(int,powers)
                            if a<b:y,p=p,y
                            delta=(i-a-x-p,j+a-y-q,i-b-x-y,j+b-p-q)
                            check(all(k>=0 and k%2==0 for k in delta),'homogeneity')
                            exp=(x,y,p,q,*(k//2 for k in delta))
                            check(min(exp)>=0 and sum(exp)==i+j,'total degree')
                            den=lcm(den,c.denominator)
                            terms.append((c,exp))
                        check(terms,'empty polynomial')
                        allpolys[a,b]=terms
                yield (i,j),keys,{k:[(int(c*den),e) for c,e in z] for k,z in allpolys.items()}

def plan(d1,d2,D,mass,radials=0):
    # Set up a straight-line multiplication table for all monomials.
    steps=[];powers={};edges=[];off=[0];coeff=[];idx=[];blocks=[]
    def node(variables):
        if not variables:return 0
        if len(variables)==1:return variables[0]
        if variables not in powers:
            a=node(variables[:-1]);b=variables[-1]
            powers[variables]=len(steps)+11
            steps.append((a,b))
        return powers[variables]
    for lam,keys,poly in read_zone(d1):
        seq={}
        a=sum(lam);r=radials-1 if radials else (d2-a)//2
        H=0
        for k,t in poly.items():
            seq[k]=len(off)-1
            for c,e in t:
                coeff.append(c)
                idx.append(node(tuple(j for j,b in enumerate(e,3) for _ in range(b))))
            off.append(len(coeff))
            H=max(H,sum(abs(c) for c,e in t))
        tup=list(product(range(r+1),keys))
        # Universal absolute bound on each unsymmetrized integer entry.
        bound=mass*(4*D)**a*D**(2*r)*H
        blocks.append((lam,len(tup),len(edges),bound))
        for (j,v),(l,z) in product(tup,repeat=2):
            edges.append((seq[v,z],node((1,)*j+(2,)*l)))
    return blocks,np.array(steps,np.uint32),np.array(off,np.uint32),coeff,np.array(idx,np.uint32),np.array(edges,np.uint32)

def primes(limit):
    M=1;pr=[]
    for i in range(32767,16384,-2):
        if any(i%j==0 for j in range(3,isqrt(i)+1,2)):continue
        M*=i;pr.append(i)
        if len(pr)%16==0 and M>2*limit:return pr
    raise ArithmeticError('too many primes')

def parameters(p):
    check(all(2**14<q<2**15 and q%2 for q in p) and len(p)==16,'bad moduli')
    return np.array([p,[pow(q,-1,65536) for q in p]],np.uint16)
def convert(v,p):
    return np.asarray([[a*65536%q for q in p] for a in v],dtype=np.uint16)
def crt_state(ps):
    Q=prod(ps)
    top=[(Q//q)*pow((Q//q)*65536,-1,q) for q in ps]
    def decode(vec):
        a=sum(x*int(r) for x,r in zip(top,vec,strict=True))%Q
        return a-Q if 2*a>Q else a
    return decode

def pointers(*buf):
    for x in buf:
        check(x.flags.c_contiguous,'memory layout')
        yield x.ctypes.data
def lanes(lib,p):
    # Boundary residues and tests of signed Montgomery arithmetic against Python.
    pi=parameters(p)
    gen=random.Random(8307)
    def vals(q):return [0,1,2,q//2,q-2,q-1]+[gen.randrange(q) for _ in range(55)]
    A=[];B=[]
    for q in p:
        x=vals(q)
        A.append([a for a,b in product(x,repeat=2)])
        B.append([b for a,b in product(x,repeat=2)])
    X=np.ascontiguousarray(np.array(A,np.uint16).T);Y=np.ascontiguousarray(np.array(B,np.uint16).T)
    out=np.empty((len(X),2,len(p)),np.uint16)
    lib.residue_test(len(X),*pointers(pi,X,Y,out))
    for i,q in enumerate(p):
        x=X[:,i].astype(np.int64);y=Y[:,i].astype(np.int64)
        check(np.array_equal(out[:,0,i],(x+y)%q),'add lane')
        check(np.array_equal(out[:,1,i],(x*y*pow(65536,-1,q))%q),'mul lane')
def replay(d1,d2,D,total,threads=2,test=False,radials=0):
    t0=time.monotonic()
    lib=compiled()
    blocks,steps,off,c,idx,edges=plan(d1,d2,D,sum(total.values()),radials)
    pr=primes(max(t[-1] for t in blocks))
    print('integer matrix entries',len(edges),'blocks',len(blocks),'multiplications',len(steps),
          'coefficients',len(c),'moduli',len(pr),'tuple count',len(total),flush=True)
    rows=list(total.items())
    residue=[]
    for start in range(0,len(pr),16):
        p=pr[start:start+16]
        lanes(lib,p)
        pi=parameters(p)
        coeff=convert(c,p)
        def batch(rows):
            values=[unpack(j,w,D) for j,w in rows]
            raw=np.array([v[:11] for v in values],dtype=np.int64)
            data=np.empty((len(rows),12,16),np.uint16)
            data[:,:11,:]=(raw[:,:,None]*65536)%np.asarray(p,np.int64)
            data[:,11,:]=convert([v[-1] for v in values],p)
            out=np.empty((len(edges),16),np.uint16)
            lib.sum_grid(len(rows),len(steps),len(off)-1,len(edges),len(idx),
                         *pointers(pi,data,steps,off,coeff,idx,edges,out))
            return out
        size=max(1,math.ceil(len(rows)/(threads*6)))
        sums=np.zeros((len(edges),16),np.int64)
        with ThreadPoolExecutor(threads) as pool:
            tasks=[pool.submit(batch,rows[a:a+size]) for a in range(0,len(rows),size)]
            for j,f in enumerate(tasks):
                sums+=f.result()
                if (j+1)%(2*threads)==0 or j==len(tasks)-1:
                    print('prime batch',start//16+1,'row batch',j+1,'of',len(tasks),
                          'elapsed',round(time.monotonic()-t0,2),flush=True)
        residue.append((sums%np.asarray(p,np.int64)).astype(np.uint16))
    decoder=crt_state(pr)
    integers=[decoder(row) for row in np.hstack(residue).tolist()]
    check(all(abs(v)<=bound for lam,n,j,bound in blocks for v in integers[j:j+n*n]),'reconstruction bound')
    if test:scalar_test(d1,d2,D,total,integers,radials)
    hashmat=hashlib.sha256()
    failed=[]
    for lam,n,a,bound in blocks:
        G=[[integers[a+i*n+j]+integers[a+j*n+i] for j in range(n)] for i in range(n)]
        hashmat.update(str((lam,G)).encode())
        if not check_pd(G):failed.append(lam)
    print('integer matrix SHA-256',hashmat.hexdigest(),'failed',len(failed),failed[:6])
    if not test:check(not failed,'not positive definite')
    print('total time',round(time.monotonic()-t0,2),flush=True)

def scalar_test(d1,d2,D,total,expected,radials=0):
    ref=[0]*len(expected)
    for key,w in total.items():
        _,u,v,*x=unpack(key,w,D)
        cur=0
        for lam,keys,polys in read_zone(d1):
            angular={label:sum(c*prod(t**p for t,p in zip(x[:8],expo,strict=True)) for c,expo in terms)
                       for label,terms in polys.items()}
            basis=list(product(range(radials if radials else (d2-sum(lam))//2+1),keys))
            for (a,i),(b,j) in product(basis,repeat=2):
                ref[cur]+=w*angular[i,j]*u**a*v**b
                cur+=1
        check(cur==len(ref),'dimensions')
    check(ref==expected,'scalar match')
    print('PASS direct Python integer comparison',len(ref))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('file',nargs='?')
    p.add_argument('d1',nargs='?',type=int,default=14)
    p.add_argument('d2',nargs='?',type=int,default=20)
    p.add_argument('threads',nargs='?',type=int,default=2)
    p.add_argument('--test',action='store_true')
    p.add_argument('--radials',type=int,default=0,
                   help='replace radial cutoff at every partition by this many powers')
    opt=p.parse_args()
    check(opt.radials>=0,'bad radial span')
    if opt.test:
        D=128
        # Asymmetric small examples, plus repeated and singular sites.
        G=[(12,-3,45,14,-25,31),(-128,43,9,-43,-9,0),(64,64,64,64,64,64)]
        Z=[2**83+303,2**89-105,2**91-103]
        X=groups(D,G,Z)
        B=dict(list(X.items())[::9])
        replay(opt.d1,opt.d2,D,B,opt.threads,True,opt.radials)
    else:
        from singletons import check as projection_check
        projection_check(opt.d1)
        print('file SHA-256',hashlib.sha256(Path(opt.file).read_bytes()).hexdigest(),flush=True)
        D,X,m=records(opt.file)
        print('size',len(m),'grid',D,'N=43',flush=True)
        total=groups(D,X,m)
        if opt.radials:
            r=len({u for row in X for u in row})
            check(r==opt.radials,'need one power per distinct radius')
            print('all radial powers 0 through',r-1,'on',r,'distinct radii')
        replay(opt.d1,opt.d2,D,total,opt.threads,radials=opt.radials)
        print('PASS exact integer fixed-size kernel',opt.d1,opt.d2)
if __name__=='__main__':main()
