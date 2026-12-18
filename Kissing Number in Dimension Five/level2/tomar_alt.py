"""Second verifier for the compact level-2 upper bound.

No algebra or polynomial coefficients from the main verifier are used.
The floating calculation proposes an integer rectangular square root.
It plays no other role. Requires a local build of expand.rs for k=4.
"""
from collections import defaultdict
import ctypes as ct,sys,zipfile,itertools as it,time,tarfile,hashlib,json
from math import comb,prod,lcm
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
from flint import fmpz_mat,fmpz_mpoly_ctx,fmpq_poly,fmpq
import numpy as np

BASE=Path(__file__).resolve().parent
ARCHIVE=BASE/'certificates'/'tomar256.zip'
START=time.perf_counter()
def out(*args):
    print('%.2f'%(time.perf_counter()-START),*args,flush=True)
def assert_that(x,*a):
    if not x:raise ArithmeticError(a)
R=fmpz_mpoly_ctx.get(('x1','x2','x3','x4','x5','x6'))
X=R.gens()
ONE=R.constant(1)
ZERO=R.constant(0)
def add(p,u,q,v):
    d=lcm(u,v)
    return (p*(d//u)+q*(d//v),d)

def check_small(M):
    # Fraction-free elimination checks all leading principal minors.
    L=[row[:] for row in M]
    n=len(M);d=1
    for i in range(n):
        e=L[i][i]
        assert_that(e>0,'minor',i)
        for j in range(i+1,n):
            for k in range(j,n):
                t,r=divmod(e*L[j][k]-L[i][k]*L[i][j],d)
                assert_that(not r,'inexact division')
                L[j][k]=t
        d=e
    return True

def prove_positive(A):
    n=len(A)
    assert_that(n and all(A[i][i]>0 for i in range(n)),'diagonal')
    assert_that(all(A[i][j]==A[j][i] for i in range(n) for j in range(i)),'asymmetry')
    if n<54:return check_small(A)
    # H = 2^104 diag(2^-e_i) A diag(2^-e_i),  0 <= H-S < 1 entrywise.
    scale=[(A[i][i].bit_length()-1)//2 for i in range(n)]
    S=[[(v<<104)>>(e+f) for f,v in zip(scale,r)] for e,r in zip(scale,A)]
    a=np.asarray(S,dtype=np.float64)*2.**-104
    for b in (32,37,41,44):
        try:L=np.linalg.cholesky(a-2.**-b*np.eye(n))
        except np.linalg.LinAlgError:continue
        B=fmpz_mat(np.rint(L*2.**52).astype(np.int64).tolist())
        D=fmpz_mat(S)-B*B.transpose()
        # S-BB^T > nI. The entrywise rounding error cannot change the sign.
        if all(int(D[i,i])>n+sum(abs(int(D[i,j])) for j in range(n) if j!=i)
               for i in range(n)):
            return True
    if n<146:return check_small(A)
    raise ArithmeticError(('positive definiteness inconclusive',n))

MODIFIED=False
DELTA={}
UPPER=Q('43.98917833')
EDGE=0
def load_delta(file,tags):
    global MODIFIED,DELTA,UPPER,EDGE
    import gzip
    raw=gzip.decompress(Path(file).read_bytes())
    out('perturbation',hashlib.sha256(raw).hexdigest())
    changes=json.loads(raw)
    p=changes['bits']
    assert_that(type(p) is int and 0<p<=256,'common denominator')
    UPPER=Q(changes['upper'])
    DELTA=changes['changes']
    assert_that(set(DELTA)<=tags|{'edge'},'extra matrix')
    if 'edge' in DELTA:
        [(a,b,c)]=DELTA.pop('edge')
        assert_that(a==b==0 and type(c) is int,'edge scalar')
        EDGE=c<<(256-p)
    assert_that(EDGE+(1<<216)>0,'edge positivity')
    for name,L in DELTA.items():
        for row in L:
            i,j,v=row
            assert_that(all(type(t) is int for t in row) and 0<=i<=j,'matrix delta')
            row[2]=v<<(256-p)
    MODIFIED=True

def get_matrix(z,tag):
    a=z.read('dense_'+tag+'.txt').splitlines()
    size,col=map(int,a[0].split())
    assert_that(size==col==len(a)-1 and size>0,'matrix',tag)
    rows=[list(map(int,x.split())) for x in a[1:]]
    assert_that(all(len(x)==size for x in rows),'columns')
    for i,j,c in DELTA.get(tag,()):
        rows[i][j]+=c
        if i!=j:rows[j][i]+=c
    # The compact certificate has no nontrivial basis transformations.
    # Interpret the matrices directly in the basis reported in the paper.
    return rows

def poly_data(raw,d):
    a={}
    for line in raw.splitlines():
        c,*s=line.split()
        t=tuple(map(int,s))
        assert_that(len(t)==max(d,1) and min(t)>=0 and sum(t)<=(20 if d else 0),'degrees')
        t+= (0,)*(6-len(t))
        assert_that(t not in a,'repeated term')
        a[t]=Q(c.replace('//','/'))
    return a

def clear(items):
    g=lcm(*(y.denominator for z in items for y in z.values()))
    return [{s:int(y*g) for s,y in p.items() if y} for p in items],g
def read_sos(z,k,tag):
    raw=z.read('poly_'+str(k)+'_'+tag+'.txt').decode().replace('\r','')
    header,body=raw.split('\n',1)
    p,m=map(int,header.split())
    data=body.split('\n\n')
    if not data[-1]:data.pop()
    assert_that(p>0 and m>0 and len(data)==p*(m+1),'polynomial format',tag,len(data),p,m)
    D=comb(k,2)
    weights=[poly_data(r,D) for r in data[:p]]
    for i,w in enumerate(weights):
        factors=[poly_data(r,D) for r in data[p+i*m:p+(i+1)*m]]
        (pref,),h=clear([w])
        V,v=clear(factors)
        P=R.from_dict(pref)
        assert_that(max((sum(a) for r in V for a in r),default=0)<=10,'degree of squares')
        assert_that(valid(k,P),'invalid factor',tag)
        yield P,V,h*v*v

@lru_cache(None)
def factors(k):
    # For each principal submatrix, use Laplace expansion along row one.
    E=dict(zip(it.combinations(range(k),2),X))
    def entry(a,b):
        return ONE if a==b else E[tuple(sorted((a,b)))]
    def det(rows,cols):
        if not rows:return ONE
        return sum(((-1)**j*entry(rows[0],v)*det(rows[1:],cols[:j]+cols[j+1:])
                    for j,v in enumerate(cols)),ZERO)
    good=[ONE]
    lists=[[(x+ONE)*(1-2*x) for x in E.values()]]
    for m in range(3,k+1):
        lists.append([det(I,I) for I in it.combinations(range(k),m)])
    for L in lists:
        for size in range(1,len(L)+1):
            good.append(sum((prod(S,start=ONE) for S in it.combinations(L,size)),ZERO))
    return good
def valid(k,P):
    if P==ZERO:return True
    for candidate in factors(k):
        e,v=next(candidate.terms())
        u=P.to_dict().get(e,0)
        if v*u>0 and v*P==u*candidate:return True
    return False


def slow(A,V):
    p=[R.from_dict(v) for v in V]
    ans=R.constant(0)
    for i,x in enumerate(p):
        if not x:continue
        u=sum((A[i][j]*p[j] for j in range(len(p)) if p[j]),ZERO)
        ans=ans+x*u
    return ans

@lru_cache(None)
def exponents():
    # Stars and bars. The breakpoints form a 6-subset of 0,...,25.
    # Its colex index is the sum of binomials in expand.rs.
    E=[None]*comb(26,6)
    for p in it.combinations(range(26),6):
        a=sum(comb(i,r) for r,i in enumerate(p,1))
        assert_that(E[a] is None,'collision')
        E[a]=(p[0],)+tuple(v-u-1 for u,v in zip(p,p[1:]))
    return E

@lru_cache(None)
def rust():
    lib=ct.CDLL(str(BASE/'scratch'/('expand.dll' if sys.platform=='win32' else 'expand.so')))
    f=lib.expand_sos
    f.argtypes=[ct.c_size_t,ct.c_size_t]+[ct.c_void_p]*4
    f.restype=ct.c_int
    return f
def matrix_bytes(A):
    assert_that(sys.byteorder=='little','little endian')
    h=b''.join(c.to_bytes(40,'little',signed=True) for row in A for c in row)
    return (ct.c_uint64*(len(h)//8)).from_buffer_copy(h)
def expand(A,V,buf):
    n=len(A)
    assert_that(len(V)==n,'dimension')
    L=max(abs(v) for r in A for v in r)
    T=sum(abs(x) for h in V for x in h.values())
    assert_that(L*T*T<1<<319,'signed residue bound')
    if T==0:return R.constant(0)
    off=[0]
    records=[]
    for p in V:
        for e,c in p.items():
            assert_that(len(e)==6 and min(e)>=0 and sum(e)<=10 and abs(c)<1<<30,'polynomial term')
            z=sum(a<<(5*j) for j,a in enumerate(e))
            records.extend((z,c))
        off.append(len(records)//2)
    offsets=(ct.c_size_t*len(off))(*off)
    t=(ct.c_int32*len(records))(*records)
    E=exponents()
    h=(ct.c_uint64*(len(E)*5))()
    ok=rust()(n,off[-1],buf,offsets,t,h)
    assert_that(ok==0,'Rust expansion',ok)
    b=bytes(h)
    result={}
    for i,e in enumerate(E):
        a=int.from_bytes(b[i*40:i*40+40],'little',signed=True)
        if a:result[e]=a
    return R.from_dict(result)

def test():
    # Deterministic differential tests including negative coefficients,
    # carries through all five limbs and all monomial degrees up to 20.
    from random import Random
    r=Random(4789)
    for n in [1,6,16]:
        V=[]
        for _ in range(n):
            p={}
            for i in range(12):
                e=[0]*6
                for j in range(min(10,i)):e[r.randrange(6)]+=1
                p[tuple(e)]=r.randint(-1000,1000)
            V.append(p)
        A=[[r.getrandbits(278)-2**277 for i in range(n)] for j in range(n)]
        A=[[a+b for a,b in zip(x,y)] for x,y in zip(A,zip(*A))]
        assert_that(slow(A,V)==expand(A,V,matrix_bytes(A)),'expansion mismatch')
    out('PASS expansion checks')

def certificate_sos(z,k,tags,only=None):
    W=R.constant(0);g=1
    selected=sorted((s for s in tags if s.startswith('sos'+str(k)) and (not only or s==only)),
                    key=lambda x:tuple(int(t) for t in x[3:].split('_')))
    for s in selected:
        A=get_matrix(z,s)
        prove_positive(A)
        out('PD',s,len(A))
        buf=matrix_bytes(A) if k==4 else None
        for e,V,d in read_sos(z,k,s):
            assert_that(len(V)==len(A),'vector length')
            square=slow(A,V) if k<4 else expand(A,V,buf)
            W,g=add(W,g,e*square,d)
        out('included',s,'terms',len(W))
    return W,g<<256


def zonals():
    p=BASE.parent/'universal'/'zonal_5.tgz'
    assert_that(hashlib.sha256(p.read_bytes()).hexdigest()=='4f51a18c0d7f731861eb80443ba5e2d93a2cfb1d3692f173f4d2476111b7b824','zonal hash')
    data={};den=1
    with tarfile.open(p) as f:
        entries={Path(x.name).name:x for x in f if x.isfile()}
        for a in range(15):
            for b in range(min(a,14-a)+1):
                indices=range(b%2,a-b+1,2)
                for h in indices:
                    for j in indices:
                        path=f'pol-5-2-[{a}, {b}]-{max(h,j)}-{min(h,j)}.txt'
                        s=[]
                        for line in f.extractfile(entries[path]).read().decode().splitlines():
                            if not line.strip():continue
                            x,y,u,v,c=line.split()
                            t=Q(c.replace('//','/'))
                            den=lcm(den,t.denominator)
                            if h<j:y,u=u,y
                            p,q,r,w=map(int,(x,y,u,v))
                            z=(a-h-p-r,b+h-q-w,a-j-p-q,b+j-r-w)
                            assert_that(all(e>=0 and e%2==0 for e in z),'frame powers')
                            s.append((t,(p,q,r,w),tuple(e//2 for e in z)))
                        assert_that(s,'empty zonal')
                        data[a,b,h,j]=s
    return data,den

def replace_cross(P):
    # Evaluate by multivariate Horner substitution.
    a,b,x,y,z,w=X
    L=(x+y+z+w,x+y-z-w,x-y+z-w,x-y-z+w)
    groups=defaultdict(dict)
    for powers,c in P.terms():
        s=tuple(map(int,powers))
        groups[s[2:]][s[:2]+(0,0,0,0)]=c
    groups={k:R.from_dict(v) for k,v in groups.items()}
    for l in L[::-1]:
        by=defaultdict(dict)
        for e,v in groups.items():by[e[:-1]][e[-1]]=v
        groups={}
        for e,r in by.items():
            top=max(r)
            val=r[top]
            for i in reversed(range(top)):val=val*l+r.get(i,ZERO)
            groups[e]=val
    return groups[()]

M_NEW=Q('44.0018822164964')
def change(A):
    row=[Q(x) for x in json.loads((BASE/'certificates'/'row.json').read_text())]
    assert_that(len(row)==len(A)-1,'row')
    for i,v in enumerate(row,1):
        v*=1<<256
        assert_that(v.denominator==1,'dyadic row')
        A[i][0]=A[0][i]=int(v)
    # A[0][0] only enters the objective.
    H=[[x*M_NEW.denominator for x in r] for r in A]
    H[0][0]=M_NEW.numerator<<256
    check_small(H)

def kernel(z,tags,include_pair=False,diagonals=False):
    lines,D=zonals()
    keys=sorted({(a,b) for a,b,h,j in lines})
    assert_that({'%d_%d'%z for z in keys}=={s for s in tags if not s.startswith('sos')},'kernel support')
    H={(1,1):R.constant(0),(1,2):R.constant(0),(2,2):R.constant(0)}
    u,v=X[:2]
    @lru_cache(None)
    def lengths(p,q,r,w):
        return (2+2*u)**p*(2-2*u)**q*(2+2*v)**r*(2-2*v)**w
    for a,b in keys:
        A=get_matrix(z,'%d_%d'%(a,b))
        if a==0:
            if MODIFIED:
                prove_positive(A)
                objective=Q(A[0][0],1<<256)
            else:
                change(A)
                objective=M_NEW
            K01=D*A[0][1]*ONE
            K02=D*sum((A[0][i+2]*u**i for i in range(11)),ZERO)
        else:prove_positive(A)
        indices=range(b%2,a-b+1,2)
        N=(20-a-b)//2+1
        start=int(a==0)+int(b==0)
        assert_that(len(A)==start+N*len(indices),'matrix order',a,b)
        positions=defaultdict(list)
        if b==0:positions[1,0]=[(0,start-1)]
        for h,i in enumerate(indices):
            positions[2,i]=[(j,start+h+j*len(indices)) for j in range(N)]
        for h,j in it.product(indices,repeat=2):
            terms=defaultdict(dict)
            for t,(p,q,r,w),L in lines[a,b,h,j]:
                terms[L][0,0,p,q,r,w]=int(t*D)
            Z=sum((lengths(*L)*R.from_dict(m) for L,m in terms.items()),ZERO)
            for i,k in H:
                T={(l,r,0,0,0,0):A[m][n] for l,m in positions[i,h] for r,n in positions[k,j]}
                if T:H[i,k]+=Z*R.from_dict(T)
    out('kernel blocks checked',len(keys),'length denominator',D)
    B,C,E=[replace_cross(H[i]) for i in ((1,1),(1,2),(2,2))]
    out('basis polynomials',len(B),len(C),len(E))
    a,b,c,d,e,f=X
    # K11, K12, K22 evaluated on a disjoint pair of pairs, then
    # restricted to common vertices. Angles within repeated points are one.
    p1=B.compose(*(ONE,)*6)+2*K01
    p2=2*K02+2*B.compose(ONE,ONE,a,a,a,a)+2*C.compose(ONE,a,ONE,a,ONE,a)+2*C.compose(ONE,a,a,ONE,a,ONE)+E.compose(a,a,ONE,a,a,ONE)
    p3=R.constant(0)
    for x,y,q in [(a,b,c),(a,c,b),(b,c,a)]:
        p3+=2*C.compose(ONE,q,x,y,x,y)+2*E.compose(x,y,ONE,y,x,q)
    p4=2*(E.compose(a,f,b,c,d,e)+E.compose(b,e,a,c,d,f)+E.compose(c,d,a,b,e,f))
    D<<=256
    assert_that(p1.is_constant(),'singleton polynomial')
    r=Q(int(p1.coeffs()[0]),D)
    assert_that(r<0,'singleton sign')
    alpha=-(1+Q(1,10**14))/r
    assert_that(alpha>0 and 1+alpha*r==-Q(1,10**14),'singleton adjustment')
    assert_that(alpha*objective<UPPER<44,'objective')
    if diagonals:
        return (alpha,objective,B.compose(*(ONE,)*6),E.compose(a,a,ONE,a,a,ONE),D)
    out('rescaled objective',alpha*objective,float(alpha*objective))
    for label,x,p in [('objective',alpha*objective,12),('eta',alpha*Q((1<<216)+EDGE,1<<256),15)]:
        m=x.numerator*10**p//x.denominator
        assert_that(m-1<x*10**p<m+1,'exact decimal bounds')
        out(label,'strictly between',m-1,'and',m+1,'over 10^',p)
    univar=[0]*21
    for powers,x in p2.terms():
        assert_that(not any(powers[1:]) and powers[0]<=20,'univariate degree')
        univar[int(powers[0])]=int(x)
    sturm(fmpq_poly(univar))
    out('pair strictly negative, higher unions',len(p3),len(p4))
    if include_pair:return alpha,objective,{2:p2,3:p3,4:p4},D
    return alpha,p3,p4,D
def sturm(P):
    a,b=fmpq(-1),fmpq(1,2)
    seq=[P,P.derivative()]
    while seq[-1]:
        seq.append(-(seq[-2]%seq[-1]))
    def changes(x):
        values=[h(x) for h in seq]
        signs=[v>0 for v in values if v]
        return sum(t!=r for t,r in zip(signs,signs[1:]))
    assert_that(P(a)<0 and P(b)<0 and changes(a)==changes(b),'Sturm test')

def edge_form(k):
    terms=dict(zip(it.combinations(range(k),2),X))
    def dot(i,j):return terms[tuple(sorted((i,j)))]
    B=R.constant(0)
    for (i,j),t in terms.items():
        h=t**4*(4*t+3)**2*(1-2*t)
        r=[dot(i,l)-dot(j,l) for l in range(k) if l not in (i,j)]
        B+=h*(sum(r)**2 if k==3 else 2*prod(r))
    return B


def run(z,tags):
    assert_that(int(z.read('rounding.txt'))==256,'scale')
    test()
    alpha,p3,p4,D=kernel(z,tags)
    # Elementary endpoint products on each of the three half-unit intervals.
    pieces=[(Q(i,2),Q(i+1,2)) for i in [-2,-1,0]]
    for l,r in pieces:
        high=(1-2*l)*max(l**4,r**4)*max((3+4*l)**2,(3+4*r)**2)
        assert_that(high<=3 and 1-2*r>=0,'edge multiplier')
    for k,p,gap,cap in [(3,p3,30,Q(81,4)),(4,p4,33,Q(81))]:
        # Check the reduced matrix without the reserved constant.
        s='sos3_1_1' if k==3 else 'sos4_1_5'
        A=get_matrix(z,s)
        A[0][0]-=1<<(256-gap)
        prove_positive(A)
        [(e,V,h)]=read_sos(z,k,s)
        q=R.from_dict(V[0])
        assert_that(q*q*e==h*ONE,'constant contribution')
        # Expand the original matrix to measure the residual.
        b,d=certificate_sos(z,k,tags)
        err,g=add(p,D,b,d)
        if EDGE:err,g=add(err,g,EDGE*edge_form(k),1<<256)
        s=Q(sum(abs(int(c)) for c in err.coeffs()),g)
        assert_that(s<Q(1,10**(22 if MODIFIED else 50)),'residual')
        minimum=alpha*(Q(1,1<<gap)-s-cap/(1<<40))
        assert_that(minimum>0,'augmented sign')
        out('union',k,'error',float(s),'strict margin',float(minimum))
    out('edge coefficient',float(alpha*Q((1<<216)+EDGE,1<<256)))
    out('PASS exact independent augmented dual, objective <',UPPER,float(UPPER))


if __name__=='__main__':
    with zipfile.ZipFile(ARCHIVE) as z:
        tags={s[6:-4] for s in z.namelist() if s.startswith('dense_') and s.endswith('.txt')}
        mode=sys.argv[1] if len(sys.argv)>1 else 'all'
        if len(sys.argv)>2:load_delta(sys.argv[2],tags)
        if mode=='test':
            test()
        elif mode=='small':
            for k in (1,2,3):certificate_sos(z,k,tags)
        elif mode.startswith('sos'):
            A,d=certificate_sos(z,int(mode[3]),tags,mode)
            out('norm',float(Q(sum(map(abs,map(int,A.coeffs()))),d)))
        elif mode=='all':
            run(z,tags)
        elif mode=='kernel':
            kernel(z,tags)
        else:raise ValueError(mode)
