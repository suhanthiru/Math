"""Low-memory checker for a four-point upper certificate on S^4.

The dense blocks are *new* integer matrices divided by a common power
of two. Their origin is immaterial for verification. The original
transformations and SOS polynomials are read from the compact archive.
Every scale in the algebra is a positive integer. Optional floating
preconditioning is used solely to propose an integer change of basis.
"""
from pathlib import Path
from fractions import Fraction as F
from math import comb,lcm,prod
from itertools import combinations,combinations_with_replacement,permutations,product
from collections import Counter,defaultdict
import hashlib,sys,zipfile,time,re,os
from flint import fmpz,fmpz_mat,fmpz_mpoly_ctx
from singletons import read_data
BASE=Path(__file__).resolve().parent
DEFAULT=BASE/'certificates'/'tomar256.zip'
def must(test,*args):
    if not test:raise ArithmeticError(args)
def timer():return round(time.monotonic()-T0,2)
T0=time.monotonic()
def frac(v):
    h=v.split(b'//')
    if len(h)==1:return int(v),1
    p,q=map(int,h)
    must(q>0,'bad denominator')
    return p,q
def read_dense(z,tag):
    with z.open('dense_'+tag+'.txt') as f:
        n,d=map(int,f.readline().split())
        must(n==d and n>0,'shape',tag,n,d)
        A=[[int(x) for x in f.readline().split()] for j in range(n)]
        must(not f.read().strip() and all(len(r)==n for r in A),'dense data')
    for i in range(n):
        must(A[i][i]>0 and all(A[i][j]==A[j][i] for j in range(i)),'diagonal/symmetry',tag,i)
    return A
def read_map(z,tag,n):
    with z.open('transform_'+tag+'.txt') as f:
        d,p=map(int,f.readline().split())
        must(n==p and d>0,'transform shape')
        T=[];I=(d==n);D=1
        for i in range(d):
            h=f.readline().split()
            must(len(h)==n,'row length')
            t={}
            for j,v in enumerate(h):
                if v in (b'0',b'0//1'):continue
                a,b=frac(v);D=lcm(D,b)
                t[j]=(a,b)
            I=I and len(t)==1 and t.get(i)==(1,1)
            T.append(t)
        must(not f.read().strip(),'trailing')
    if I:return None,1
    R=fmpz_mat(d,n)
    for i,row in enumerate(T):
        for j,(p,q) in row.items():R[i,j]=p*(D//q)
    return R,D
def positive_rows(A):
    # Exact downward Schur recursion. At each step the entrywise error
    # between ideal and rounded block before the shift has absolute
    # value < 1. Subtracting its order times I is conservative.
    n=len(A)
    B=[[v<<24 for v in row[:i+1]] for i,row in enumerate(A)]
    for k in range(n):
        p=B[k][k]
        must(p>0,'Schur failure',k,n)
        v=[B[j][k] for j in range(k+1,n)]
        for l,x in enumerate(v):
            a=k+1+l
            row=B[a]
            for j in range(l+1):
                row[k+1+j]-=(x*v[j])//p
            row[a]-=n-k-1
    return True
def precondition(D):
    # Choose B by any means. A strictly diagonally dominant positive
    # symmetric integer B D B^T proves both B invertible and D positive.
    import numpy as np
    try:
        A=np.asarray(D,dtype=np.float64)
        L=np.linalg.cholesky(A)
        U=np.linalg.inv(L)
        H=U/np.max(abs(U),axis=1)[:,None]
        if not np.isfinite(H).all():return False
        V=fmpz_mat(np.rint(H*(1<<52)).astype(np.int64).tolist())
        R=(V*fmpz_mat(D))*V.transpose()
        for i in range(len(D)):
            if R[i,i]<=sum(abs(R[i,j]) for j in range(len(D)) if i!=j):return False
        return True
    except (np.linalg.LinAlgError,ValueError,OverflowError):
        return False

def matrix(z,tag,verify=True):
    A=read_dense(z,tag)
    n=len(A)
    if verify:
        if n<75 or not precondition(A):
            if n>=230:print('using rounded Schur recursion',tag,n,timer(),flush=True)
            positive_rows(A)
    T,g=read_map(z,tag,n)
    if T is not None:
        B=T*fmpz_mat(A)*T.transpose()
        A=[[int(v) for v in r] for r in B.tolist()]
    return A,g*g

def info(z):
    names=set(z.namelist())
    must(len(names)==len(z.namelist()),'duplicate filename')
    q=int(z.read('rounding.txt'))
    must(1<=q<=1024,'dyadic scale')
    meta=z.read('metadata.txt').split()
    print('certificate bits',q,'metadata',meta,timer(),flush=True)
    must(meta[:6]==[b'codebound',b'5',b'4399//100',b'1//2',b'14',b'20'],'metadata')
    dense={n[6:-4] for n in names if n.startswith('dense_') and n.endswith('.txt')}
    maps={n[10:-4] for n in names if n.startswith('transform_') and n.endswith('.txt')}
    must(dense==maps,'matrix/transform mismatch')
    for tag in dense:must(re.fullmatch(r'(\d+_\d+|sos[1234](_\d+)*)',tag),'unexpected tag',tag)
    return q,sorted(dense)
def scan(z,allblocks=False):
    q,tags=info(z)
    summary=Counter()
    for tag in tags:
        A=read_dense(z,tag)
        n=len(A)
        T,g=read_map(z,tag,n)
        summary['kernel' if not tag.startswith('sos') else tag[:4]]+=1
        extra=''
        if tag.startswith('sos'):
            file='poly_'+tag[3]+'_'+tag+'.txt'
            with z.open(file) as f:
                rank,d=map(int,f.readline().split())
                extra=('rank',rank,'size',d,'bytes',z.getinfo(file).file_size)
        print(tag,n,'map',0 if T is None else T.nrows(),'den',g,'bits',
              max(abs(x).bit_length() for r in A for x in r),extra,timer(),flush=True)
        if allblocks:matrix(z,tag,True)
    print('summary',summary,timer(),flush=True)

# Universal polynomial ring. At union size k use the first binomial(k,2)
# variables in lexicographic edge order, leaving the others idle.
R=fmpz_mpoly_ctx.get(('a','b','c','d','e','f'))
V=R.gens()
def zero():return R.constant(0)
def one():return R.constant(1)
def norm1(p):return sum(abs(int(v)) for v in p.coeffs())
def scalesum(P,den,Q,denq):
    m=lcm(den,denq)
    return P*(m//den)+Q*(m//denq),m
def butterfly(P,l,r):
    # The input powers x^i y^j become (x+y)^i (x-y)^j.
    table={}
    out=defaultdict(int)
    for exp,c in P.items():
        a,b=exp[l],exp[r]
        if (a,b) not in table:
            q=[]
            for j in range(a+b+1):
                t=sum((-1)**(j-i)*comb(a,i)*comb(b,j-i)
                      for i in range(max(0,j-b),min(a,j)+1))
                if t:q.append((a+b-j,j,t))
            table[a,b]=q
        v=list(exp)
        for x,y,t in table[a,b]:
            v[l]=x;v[r]=y
            out[tuple(v)]+=c*t
    return {e:f for e,f in out.items() if f}
def convert_cross(P):
    # Formal arguments x,y,z,w become transformed cross products
    # x+y+z+w, x+y-z-w, x-y+z-w, x-y-z+w. See scaling_factors.
    A={tuple(map(int,e)):int(c) for e,c in P.terms()}
    for i,j in ((2,3),(4,5),(2,4),(3,5)):A=butterfly(A,i,j)
    return {(a,b,x,y,z,w):c for (a,b,x,z,y,w),c in A.items()}

def zone_data(P,a,b,i,j):
    # An exponent sequence is in order 11,21,12,22.
    for (h,k,l,m),v in P[a,b,max(i,j),min(i,j)].items():
        if i<j:k,l=l,k
        f=(a-i-h-l,b+i-k-m,a-j-h-k,b+j-l-m)
        must(all(d>=0 and d%2==0 for d in f),'invalid length degree')
        yield v,(h,k,l,m),tuple(d//2 for d in f)
def make_kernel(z,bits,tags,verify=True):
    polys=read_data(14)
    A={};masses={}
    expect=sorted({(a,b) for a,b,i,j in polys})
    D=lcm(*(v.denominator for P in polys.values() for v in P.values()))
    must({str(a)+'_'+str(b) for a,b in expect}=={s for s in tags if not s.startswith('sos')},'kernel names')
    for a,b in expect:
        A[a,b],masses[a,b]=matrix(z,str(a)+'_'+str(b),verify)
    G=lcm(*masses.values())
    scale=(1<<bits)*D*G
    print('Kernel',len(A),'PD',verify,'denominator bits',scale.bit_length(),timer(),flush=True)
    U,W=V[:2]
    lengths=(2*(1+U),2*(1-U),2*(1+W),2*(1-W))
    cache={}
    P={n:zero() for n in combinations_with_replacement(range(3),2)}
    for a,b in expect:
        M=A[a,b]
        keys=list(range(b%2,a-b+1,2))
        deg=(20-a-b)//2
        basis=([(0,0,0)] if a==0 else [])+([(1,0,0)] if b==0 else [])+[(2,j,i) for j in range(deg+1) for i in keys]
        must(len(M)==len(basis),'kernel dimension',a,b,len(M),len(basis))
        slots=defaultdict(list)
        for x,(s,r,i) in enumerate(basis):slots[s,i].append((r,x))
        s=G//masses[a,b]
        for i,j in product(keys,repeat=2):
            Z=zero()
            for v,exp,t in zone_data(polys,a,b,i,j):
                if t not in cache:
                    cache[t]=prod((h**r for h,r in zip(lengths,t)),start=one())
                C=R.from_dict({(0,0)+exp:int(v*D)})
                Z.iadd(cache[t]*C)
            for l,r in P:
                if not slots[l,i] or not slots[r,j]:continue
                Q=R.from_dict({(h,u,0,0,0,0):s*M[x][y] for h,x in slots[l,i] for u,y in slots[r,j]})
                P[l,r].iadd(Z*Q)
    print('Transformed basis sizes',[(k,len(v)) for k,v in P.items()],timer(),flush=True)
    Q={k:convert_cross(p) for k,p in P.items()}
    print('Raw cross product sizes',[(k,len(v)) for k,v in Q.items()],timer(),flush=True)
    must(len(Q[0,0])==1,'objective')
    objective=F(next(iter(Q[0,0].values())),scale)
    must(F(43)<objective<F(44),'bad objective')
    print('objective',objective,flush=True)
    result={}
    for k in range(1,5):
        E=list(combinations(range(k),2))
        L=[t for j in range(3) for t in combinations(range(k),j)]
        H=defaultdict(int)
        def idx(u,v):
            if u==v:return -1
            return E.index(tuple(sorted((u,v))))
        for I,J in combinations_with_replacement(L,2):
            if len(set(I+J))!=k:continue
            i,j=(I[0],I[-1]) if I else (0,0)
            l,r=(J[0],J[-1]) if J else (0,0)
            pos=(idx(i,j),idx(l,r),idx(i,l),idx(i,r),idx(j,l),idx(j,r))
            f=1 if I==J else 2
            for e,c in Q[len(I),len(J)].items():
                ex=[0]*7
                for h,v in zip(pos,e):ex[h]+=v
                H[tuple(ex[:6])]+=f*c
        if k==1:H[(0,)*6]+=scale
        result[k]=R.from_dict(dict(H))
        print('union',k,'terms',len(result[k]),'degree',int(result[k].total_degree()),
              'l1',float(F(norm1(result[k]),scale)),timer(),flush=True)
    return objective,result,scale

def determinant(G):
    n=len(G)
    a=zero()
    for P in permutations(range(n)):
        sign=(-1)**sum(x>y for x,y in combinations(P,2))
        a.iadd(sign*prod((G[i][P[i]] for i in range(n)),start=one()))
    return a
def square_weights(k):
    # Primitive integer polynomials proportional to valid nonnegative
    # prefactors. Preserve the sign of the original polynomial.
    E=list(combinations(range(k),2))
    candidates=[one()]
    if k>=2:
        G=[[one() for _ in range(k)] for _ in range(k)]
        for t,(a,b) in zip(V,E):G[a][b]=G[b][a]=t
        if k>=3:candidates.append(determinant(G))
        orbits=[[(1+t)*(1-2*t) for t in V[:len(E)]]]
        if k==4:
            orbits.append([determinant([[G[i][j] for j in A] for i in A])
                           for A in combinations(range(4),3)])
        for O in orbits:
            polys=[one()]
            for x in O:
                polys.append(zero())
                for j in range(len(polys)-1,0,-1):polys[j].iadd(polys[j-1]*x)
            candidates+=polys[1:]
    return [q//q.content() for q in candidates]
def read_poly(f,k):
    q={};den=1
    while True:
        line=f.readline()
        must(line,'early EOF')
        terms=line.split()
        if not terms:break
        c,*b=terms
        s,t=frac(c)
        n=max(1,comb(k,2))
        powers=tuple(map(int,b))
        must(len(powers)==n and min(powers)>=0 and sum(powers)<=20 and powers not in q,'monomial')
        q[powers]=s,t
        den=lcm(den,t)
    return {p+(0,)*(6-len(p)):s*(den//t) for p,(s,t) in q.items() if s},den
def polyfile(z,k,tag,valid):
    with z.open('poly_'+str(k)+'_'+tag+'.txt') as f:
        rank,m=map(int,f.readline().split())
        must(rank>0 and m>0,'vector count')
        weight=[]
        for _ in range(rank):
            p,d=read_poly(f,k)
            e=R.from_dict(p)
            must(e.is_zero() or any(e==e.content()*w for w in valid),'invalid weight',tag)
            weight.append((e,d))
        for e,d in weight:
            V=[];dens=[];D=1
            for j in range(m):
                p,t=read_poly(f,k)
                must(all(2*sum(j)+int(e.total_degree())<=20 for j in p),'SOS degree',tag)
                V.append(p);dens.append(t);D=lcm(D,t)
            for i,x in enumerate(dens):
                if x!=D:V[i]={k:v*(D//x) for k,v in V[i].items()}
            yield e,d*D*D,V
        must(not f.read().strip(),'unexpected polynomial')
def plus_pyramid(B,x):
    for j in range(len(B)):
        if B[j] is None:
            B[j]=x;return
        x.iadd(B[j]);B[j]=None
    B.append(x)
def sum_squares(F,V):
    # Collect V_i * (F_ii V_i + 2*sum_{j<i} F_ij V_j).
    order=sorted((i for i,v in enumerate(V) if v),key=lambda i:len(V[i]))
    pyramid=[];data=[];exponents=[];ids={}
    for i in order:
        row=F[i];p=V[i]
        data.append((i,[(ids.setdefault(k,len(ids)),v) for k,v in p.items()]))
        if len(exponents)<len(ids):exponents=list(ids)
        a=[0]*len(ids)
        for j,L in data:
            m=row[j] if j==i else 2*row[j]
            for l,v in L:a[l]+=m*v
        U=R.from_dict(dict(zip(exponents,a)))
        plus_pyramid(pyramid,R.from_dict(p)*U)
    return sum((x for x in pyramid if x is not None),start=zero())
def sos_part(z,k,bits,tags,verify=True,only=None,method=sum_squares):
    valid=square_weights(k)
    W=zero();den=1
    selected=[s for s in tags if s.startswith('sos'+str(k)) and (not only or s==only)]
    for tag in selected:
        t=time.monotonic()
        A,g=matrix(z,tag,verify)
        print('block',tag,'size',len(A),'transform den bits',g.bit_length(),'PD',verify,timer(),flush=True)
        for e,d,V in polyfile(z,k,tag,valid):
            must(len(V)==len(A),'wrong polynomial width')
            U=method(A,V)
            W,den=scalesum(W,den,e*U,g*d)
        del A
        print('subtotal',tag,'terms',len(W),'bits',den.bit_length(),'took',round(time.monotonic()-t,2),timer(),flush=True)
    return W,den<<bits
def check_constraint(k,H,h,W,w):
    res,g=scalesum(H,h,W,w)
    power=int(res.total_degree())
    err=F(norm1(res),g)
    print('constraint',k,'terms',len(res),'degree',power,'l1 error',float(err),'bits in denominator',g.bit_length(),flush=True)
    if err>=F(1,10**18):
        largest=sorted(((abs(int(v)),e,int(v)) for e,v in res.terms()),reverse=True)[:5]
        print('excess',[(e,float(F(c,g))) for _,e,c in largest],flush=True)
        raise ArithmeticError('insufficient slack')
    return err
def run(archive,mode='all',target=''):
    print('file',archive,flush=True)
    with zipfile.ZipFile(archive) as z:
        bits,tags=info(z)
        if mode=='scan':return scan(z)
        if mode=='pd':return scan(z,True)
        if mode=='sos':
            tag=target
            W,w=sos_part(z,int(target[3]),bits,tags,True,tag)
            print('sos l1',float(F(norm1(W),w)),timer())
            return
        must(mode in ('all','kernel','test','small'),'mode')
        obj,P,Q=make_kernel(z,bits,tags,verify=mode!='test')
        if mode=='kernel':return
        from adjust import adjust
        adj_obj,alpha=adjust(z,bits,obj,P,Q,BASE/'certificates'/'row.json')
        errs=[]
        for k in range(1,5 if mode!='small' else 4):
            W,w=sos_part(z,k,bits,tags,verify=mode!='test')
            errs.append(check_constraint(k,P[k],Q,W,w))
        if mode!='all':return
        # The independent explicit dual enforces strictly negative
        # pointwise bounds at each union size, with the nonzero cut.
        from explicit import check_univariate,check_unions,M,eta
        check_univariate()
        check_unions()
        mix=F(1,10**7)
        slack=F(3,17778488896000)
        must(len(errs)==4 and all((1-mix)*alpha*r<mix*slack for r in errs),'strict sign after blending')
        value=(1-mix)*adj_obj*alpha+mix*M
        must(value<F('43.98918')<44 and mix*eta>0,'strict objective')
        print('PASS augmented continuous dual at (14,20)',value,'< 43.98918 < 44',flush=True)
        print('coefficient of the degree-nine test',eta*mix,'elapsed',timer(),flush=True)
if __name__=='__main__':
    run(DEFAULT,*sys.argv[1:])
