"""Directed fixed-point evaluation of all primal matrix blocks. No matrix floating point in the proof.
Usage: python level2/exact.py [<atom table .npz or 1418> d1 d2 threads]
"""
from pathlib import Path
import ctypes as c, itertools as it, math, os, random, sys, time
from fractions import Fraction as Q
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from atoms import BASE, published, offsets, read_old
sys.path.insert(0,str(BASE.parent/'universal'))
from zones import read_data

B=119
SHIFT=16
ONE=1<<B
def demand(b,why):
    if not b: raise ArithmeticError(str(why))
def qstr(n):
    return n.to_bytes(16,'little',signed=True)
def aligned(buf):
    """Allocate a 16-byte-aligned i128 input or output buffer for Rust."""
    n=buf if isinstance(buf,int) else len(buf)
    mem=c.create_string_buffer(n+15)
    offset=(-c.addressof(mem))%16
    arr=(c.c_char*n).from_buffer(mem,offset)
    demand(c.addressof(arr)%16==0,'alignment')
    if not isinstance(buf,int):c.memmove(arr,buf,n)
    return arr
def tofixed(x,scale):
    p,q=float(x).as_integer_ratio()
    demand(scale%q==0,("not exact dyadic",x,scale))
    return (scale//q)*p
def bareiss(A):
    """Exact leading minors. Upper triangle only."""
    M=[r.copy() for r in A]
    p=1
    piv=[]
    for i in range(len(M)):
        d=M[i][i]
        if d<=0:return False,i,d,piv
        for j in range(i+1,len(M)):
            v=M[i][j]
            for k in range(j,len(M)):
                n,r=divmod(d*M[j][k]-v*M[i][k],p)
                demand(r==0, "Bareiss division failed")
                M[j][k]=n
        piv.append(Q(d,p));p=d
    return True,-1,p,piv
def det(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**j*v*det([r[:j]+r[j+1:] for r in A[1:]]) for j,v in enumerate(A[0]) if v)
def is_psd(G):
    # Symmetric elimination with full zero-pivot rows checked.
    n=len(G)
    M=[r[:] for r in G]
    p=1
    for j in range(n):
        d=M[j][j]
        if d<0:return False
        if d==0:
            if any(M[j][j:]):return False
            continue
        for k in range(j+1,n):
            for h in range(k,n):
                u,r=divmod(M[k][h]*d-M[j][k]*M[j][h],p)
                demand(r==0,'principal division')
                M[k][h]=u
        p=d
    return True

def pack(xs,w,check=True):
    """Verify exact domains. Store 6 fixed-point edges in a 4x4 layout + a scaled weight.
    Also evaluate b_3 and b_4 directly using exact Python integers."""
    demand(len(xs)==4 and len(xs[0])==1,'sizes')
    m=sum(map(len,xs))
    demand(m==len(w) and m<=1<<21,'total rows')
    demand(w.dtype==np.dtype('d'),'weights dtype')
    den=1<<(B-SHIFT)
    rows=[]; mass=0; i=0; degree9=[]
    for s,X in enumerate(xs,1):
        demand(X.dtype==np.dtype('d') and X.shape[1:]==(math.comb(s,2),),'Gram shape')
        ed=list(it.combinations(range(s),2))
        b=0
        for row in X:
            z=tofixed(w[i],den);i+=1
            demand(0<=z<ONE,('weight',i))
            mass+=z
            G=[[ONE]*4 for _ in range(4)]
            for v,(a,c_) in zip(row,ed):
                u=tofixed(v,ONE)
                demand(-ONE<=u<=ONE//2 and u%4==0,'angle or precision')
                G[a][c_]=G[c_][a]=u
            if check:
                demand(is_psd([r[:s] for r in G[:s]]),('inadmissible',i))
            if s>=3:
                for a,c_ in ed:
                    u=G[a][c_]
                    h=(ONE-2*u)*u**4*(3*ONE+4*u)**2
                    d=[G[a][j]-G[c_][j] for j in range(s) if j not in (a,c_)]
                    b+=z*h*(d[0]**2 if s==3 else 2*d[0]*d[1])
            rows.append(b''.join(qstr(G[a][c_]) for a,c_ in it.combinations(range(4),2))+qstr(z))
        degree9.append(Q(b,den*ONE**9))
    demand(mass<1<<(20+B-SHIFT),'total mass')
    return b''.join(rows),degree9,Q(mass,den)
def native():
    lib=c.CDLL(str(BASE/'scratch'/'exact.dll'))
    lib.moment.argtypes=[c.c_size_t]*6 + [c.c_void_p]*8
    lib.moment.restype=c.c_int
    lib.checkmul.argtypes=[c.c_size_t]+[c.c_void_p]*3
    lib.checkmul.restype=None
    return lib
def check_mul(lib):
    r=random.Random(381)
    vals=[0,1,-1,ONE-1,ONE,-ONE,(1<<64)-1,(ONE*2)-1,1-2*ONE]
    pairs=list(it.product(vals,repeat=2))+[(r.randrange(1-2*ONE,2*ONE),r.randrange(1-2*ONE,2*ONE)) for _ in range(8192)]
    x=b''.join(qstr(a) for a,b in pairs);y=b''.join(qstr(b) for a,b in pairs)
    target=b''.join(qstr((1 if a*b>=0 else -1)*(abs(a*b)//ONE)) for a,b in pairs)
    res=aligned(len(target))
    lib.checkmul(len(pairs),aligned(x),aligned(y),res)
    demand(target==res.raw,'qmul test')
def unions(s):
    """Use bitmasks for each subset pair J,K with J union K full."""
    def pad(a):
        p=[j for j in range(s) if (a>>j)&1] or [0]
        return (p[0],p[-1])
    gr=[]
    for a,b in it.combinations_with_replacement(range(1<<s),2):
        if a|b!=(1<<s)-1 or max(a.bit_count(),b.bit_count())>2:continue
        if a.bit_count()>b.bit_count():a,b=b,a
        gr.append(pad(a)+pad(b)+(a.bit_count(),b.bit_count()))
    return np.asarray(gr,np.int32)
class Table:
    def __init__(self,d1,d2,pair_only=False,low=0):
        demand(0<=low<=d1<=26 and d1<=d2<=48,'degrees')
        self.d1=d1; self.d2=d2
        self.pair_only=pair_only
        if d1>18 or low:
            from highzones import read_data as extended
            P=extended(d1,low)
            if low:P.update(read_data(0))
        else:P=read_data(d1)
        self.dag=[]
        def unit(i):
            return tuple(int(j==i) for j in range(8))
        powers={unit(i):1+i for i in range(-1,8)}
        def slot(e):
            if e not in powers:
                # Balanced factoring, shared across polynomials.
                total=sum(e)//2
                v=[]
                for t in e:
                    v.append(min(total,t))
                    total-=v[-1]
                w=tuple(t-i for t,i in zip(e,v))
                j,k=slot(tuple(v)),slot(w)
                powers[e]=len(self.dag)+9
                self.dag.append((j,k))
            return powers[e]
        self.blocks=[]
        terms=[]; po=[0]; cells=[[] for _ in range(9)]
        self.nc=0
        for a,b in sorted({k[:2] for k in P}):
            I=range(b%2,a-b+1,2)
            denom=math.ceil(max(sum(map(abs,P[a,b,i,j].values())) for i in I for j in I if j<=i))
            index={}; max_terms=0
            for i,j in it.product(I,I):
                index[i,j]=len(po)-1
                poly=P[a,b,max(i,j),min(i,j)]
                max_terms=max(max_terms,len(poly))
                for (q,r,s,t),v in poly.items():
                    if j>i:r,s=s,r
                    rest=[a-i-q-s,b+i-r-t,a-j-q-r,b+j-s-t]
                    demand(all(z>=0 and z%2==0 for z in rest),'degrees')
                    e=(q,r,s,t)+tuple(z//2 for z in rest)
                    demand(sum(e)==a+b,'homogeneity')
                    # truncate toward zero so absolute coefficient mass stays <= 1
                    coeff=int(ONE*v/denom)
                    terms.append(qstr(coeff)+qstr(slot(e)))
                po.append(len(terms))
            basis=[]
            if not pair_only and a==0:basis.append((0,0,0))
            if not pair_only and b==0:basis.append((1,0,0))
            for i in I:
                for j in range(1+(d2-a-b)//2):basis.append((2,i,j))
            n=len(basis)
            self.blocks.append(((a,b),basis,self.nc,denom,max_terms))
            for (l,i,p),(r,j,q) in it.combinations_with_replacement(basis,2):
                cells[3*l+r].append((self.nc,index[i,j],p,q,index[j,i] if l==r else -1))
                self.nc+=1
        demand(self.blocks[0][0]==(0,0) and self.blocks[0][3]==1,'trivial first')
        self.products=np.array(self.dag,np.uint32)
        self.po=np.array(po,np.int32)
        self.raw=b''.join(terms)
        self.terms=aligned(self.raw)
        self.eo=np.cumsum([0]+list(map(len,cells)),dtype=np.int32)
        self.cells=np.array(sum(cells,[]),np.int32)
        self.groups=[unions(s) for s in range(1,5)]
        demand([len(v) for v in self.groups]==[2,5,6,3],'unions')
        self.lib=native()
    def chunk(self,s,packed):
        demand(len(packed)%112==0,'bytes')
        p=len(packed)//112
        z=aligned(16*self.nc)
        g=self.groups[s-1]
        ok=self.lib.moment(p,self.nc,self.d2//2,len(g),len(self.po)-1,len(self.dag),
                           aligned(packed),g.ctypes.data,self.products.ctypes.data,self.po.ctypes.data,
                           self.terms,self.eo.ctypes.data,self.cells.ctypes.data,z)
        demand(ok==0,('native',ok))
        data=z.raw
        return [int.from_bytes(data[i:i+16],'little',signed=True) for i in range(0,len(data),16)]
    def evaluate(self,xs,packed,threads=4):
        demand(not self.pair_only,'use fixed-cardinality evaluation for pair-only tables')
        cols=[0]*self.nc
        cols[0]=1<<(B-SHIFT)
        start=0
        t0=time.monotonic()
        with ThreadPoolExecutor(threads) as pool:
            for s,X in enumerate(xs,1):
                chunk=max(256,math.ceil(len(X)/(threads*5)))
                jobs=[pool.submit(self.chunk,s,packed[112*(start+j):112*(start+min(j+chunk,len(X)))]) for j in range(0,len(X),chunk)]
                for i,f in enumerate(jobs):
                    cols=list(map(int.__add__,cols,f.result()))
                    if i%threads==threads-1 or i+1==len(jobs):print("k",s,"chunks",i+1,"of",len(jobs),"time",round(time.monotonic()-t0,1),flush=True)
                start+=len(X)
        return cols
    def test(self,cols,m,mass,orientations=12):
        margins=[]
        for lam,basis,off,den,nmon in self.blocks:
            d=sum(lam)
            # monomial multiplication error < d ulps, coefficient input and
            # last multiply <2*nmon, radial powers and products <= d2+2.
            f=d+2*nmon+self.d2+3
            # <= six unordered subset pairs, two orientations each.
            err=math.ceil(orientations*(mass*f/(1<<SHIFT)+m))
            n=len(basis)
            A=[[0]*n for _ in basis]
            for k,(i,j) in enumerate(it.combinations_with_replacement(range(n),2)):
                A[i][j]=A[j][i]=cols[off+k]-int(i==j)*n*err
            ok,p,d,pivs=bareiss(A)
            demand(ok,('not proved positive',lam,p,float(Q(d,1<<(B-SHIFT))) if p==0 else ''))
            margins.append((min(pivs)/err,lam))
        print('PD blocks',len(margins),'min pivot/error diagnostic',float(min(margins)[0]),min(margins)[1])
def load(src):
    if src=='1418':return published()
    if src.startswith('old'):return read_old(int(src[3:]))
    if src.endswith('.json.gz'):
        # Canonical portable tables. Check exact binary64 recovery, including
        # numerators that are longer than the binary64 mantissa.
        import json,gzip
        W=json.loads(gzip.decompress(Path(src).read_bytes()))
        def dec(n,p):
            demand(type(n) is int and type(p) is int and 0<=p<=110,'bad dyadic')
            x=math.ldexp(float(n),-p)
            demand(tofixed(x,1<<p)==n,'dyadic not exactly representable')
            return x
        xs=[np.empty((1,0))];v=[dec(W['Nnum'],W['ZQ'])]
        for k in [2,3,4]:
            rows=[]
            for s,t,z in W['atoms']:
                if s==k:
                    rows.append([dec(u,W['Q']) for u in t])
                    v.append(dec(z,W['ZQ']))
            xs.append(np.array(rows,dtype='d').reshape(-1,math.comb(k,2)))
        demand(len(v)==len(W['atoms'])+1,'bad record type')
        return xs,np.array(v)
    with np.load(src,allow_pickle=False) as f:
        return [np.zeros((1,0)),f['x2'],f['x3'],f['x4']],f['w']
def main():
    src=sys.argv[1] if len(sys.argv)>1 else '1418'
    d1,d2,nt=map(int,sys.argv[2:5]) if len(sys.argv)>=5 else (14,18,4)
    xs,w=load(src)
    tab=Table(d1,d2)
    print('degrees',d1,d2,'atoms',list(map(len,xs)),'coordinates',tab.nc,'DAG',len(tab.dag),'terms',len(tab.raw)//32,flush=True)
    check_mul(tab.lib)
    packed,bb,mass=pack(xs,w)
    N=Q.from_float(float(w[0]))
    print('exact domains passed. N',N,'=',float(N),'B3',float(bb[2]),'B4',float(bb[3]),'sum',float(sum(bb)),flush=True)
    out=tab.evaluate(xs,packed,nt)
    tab.test(out,len(w),mass)
    print('certified unaugmented floor',N)
    if sum(bb)>=0:
        print('PASS degree-nine floor',N,'B',sum(bb))
    else: print("This list fails the degree-nine inequality.")
if __name__=='__main__':main()
