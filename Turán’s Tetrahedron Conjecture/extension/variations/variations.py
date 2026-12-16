"""Discovery library for second variations. No floating-point computation is a proof."""
import ctypes as ct, os, sys, time, json
from functools import lru_cache
from itertools import combinations,permutations
from math import comb
from pathlib import Path
import numpy as np
DIR=Path(__file__).resolve().parent
ROOT=DIR.parent.parent
sys.path[:0]=[str(ROOT),str(ROOT/'.deps')]
from scipy import sparse
from correia import hessian as hs
D=63*10**18
C=10**11
W0=np.fromfile(ROOT/'correia'/'cert.bin',dtype='<i8',count=5120).reshape(1024,5)
values,idx=np.unique(W0,return_inverse=True)
idx=idx.reshape(W0.shape)
lib=ct.CDLL(str(DIR/('kernels.dll' if os.name=='nt' else 'kernels.so')))
lib.initialize()
def ptr(a):
    assert a.flags.c_contiguous
    return ct.c_void_p(a.ctypes.data)
def cpu(name,*args):
    getattr(lib,name)(*(ptr(a) if isinstance(a,np.ndarray) else int(a) for a in args))
def rows(x,v):
    out=np.empty(len(x),float)
    cpu('rows'+str(x.itemsize*8),len(x),x.shape[1],x,np.ascontiguousarray(v,float),out)
    return out
def cols(x,v,n):
    out=np.zeros(n,float)
    cpu('cols'+str(x.itemsize*8),len(x),x.shape[1],x,np.ascontiguousarray(v,float),out)
    return out
def colex(n,r):return sorted(combinations(range(n),r),key=lambda t:t[::-1])
def reindex(elements,p):
    return [elements.index(tuple(sorted(p[i] for i in s))) for s in elements]
def bitperm(order,arr):
    return sum(((arr>>i)&1)<<v for i,v in enumerate(order))
def triples(j,n):
    return [t for b,t in enumerate(colex(n,3)) if j>>b&1]
def scores():
    path=DIR/'scores.npy'
    if not path.exists():
        z=np.empty((1295600,6),float)
        for i,l in enumerate(open(ROOT/'correia'/'hosts.txt')):
            h,a,b,c,u,v,_=map(int,l.split())
            z[i]=(h,a/D,b/D,c/D,(h.bit_count()*(D//35)+a+b+c+6000000*u)/D,1+v/(105*C))
        assert i+1==1295600
        np.save(path,z)
    z=np.load(path)
    return z[:,0].astype('u8'), z[:,1:4], z[:,4], z[:,5]

@lru_cache(None)
def sixdata():
    lut=np.full(2**20,2**32-1,'u4')
    forbidden=[sum(1<<hs.bit(*t) for t in combinations(s,3)) for s in combinations(range(6),4)]
    J=[];aut=[]
    for j in range(2**20):
        if lut[j]!=2**32-1 or any(j&f==f for f in forbidden):continue
        orbit=hs.lookup(hs.TABLE,j)
        a=np.flatnonzero(orbit==j)
        aut.append(np.array([hs.P[i] for i in a]))
        # orbit contains p(j) for each p; use inverse to map links back to j.
        inv=np.arange(720,dtype='u4')
        lut[orbit]=(len(J)<<10)+inv
        J.append(j)
    assert len(J)==964
    pinv=np.array([hs.P.index(tuple(np.argsort(p))) for p in hs.P])
    links=hs.lookup(hs.LNK,np.arange(32768))[pinv].astype('u2')
    assert links.shape==(720,32768)
    return lut,links,J,aut
def features(h,k):
    h=np.ascontiguousarray(h,'u8')
    n=len(h)
    out=np.empty((n,{2:2520,4:210,5:21,6:7}[k]), 'u2' if k in (2,5) else 'u4')
    cpu('evaluate'+str(k),n,h,out,*(sixdata()[:2] if k==6 else ()))
    if k==6:assert out.max()<964*32768
    return out
def degree(t):
    v=np.arange(32768)
    out=np.zeros((32768,len(values)))
    for i in range(5):out[v,idx[v%1024,i]]+=(((v>>(10+i))&1)-t)/105
    return out
def scalar_table(w,b,s):
    v=np.arange(32768)
    return sum(w[v%1024,i]*(b*((v>>(10+i))&1)+s)/105 for i in range(5))
def scatter(shape,coords,weights):
    return sparse.coo_matrix((np.broadcast_to(weights,coords[0].shape).ravel(),tuple(c.ravel() for c in coords)),shape).tocsr()
def symmetrize(k):
    # Project raw matrices from canonical type to all labelled root masks.
    if k==2:
        d,r,nt=18,1,1
        flag=[(0,2,3),(1,2,3)]
    else:d,r,nt=68,16,4
    R=[];T=[];D=[]
    ids=np.arange(d)
    for raw in range(r if k==2 else 15):
        j=raw.bit_count()
        jj=(1<<j)-1
        maps=[]
        for p in permutations(range(k)):
            if bitperm(reindex(colex(k,3),p),raw)!=jj:continue
            if k==2:
                pp=list(p)+[2,3]
                f=reindex([(0,1,2),(0,1,3),*flag],pp)
            else: f=reindex(colex(4,2),p)
            v=np.r_[p,k+bitperm(f,np.arange(d-k))]
            assert len(set(v))==d
            maps.append(v)
        for v in maps:
            R.append(raw*d*d+np.arange(d*d))
            T.append((j*d*d+v[:,None]*d+v).ravel())
            D.append(np.full(d*d,1./len(maps)))
    return sparse.coo_matrix((np.concatenate(D),(np.concatenate(R),np.concatenate(T))),shape=(r*d*d,nt*d*d)).tocsr()
class Mixed:
    def __init__(self,k):
        assert k in (2,4)
        self.k=k;self.d=d=18 if k==2 else 68
        self.nt=nt=1 if k==2 else 4
        self.split=S=512 if k==2 else (1<<17)
        self.count=L=640 if k==2 else S+(1<<18)
        self.den=1260 if k==2 else 105
        self.sym=symmetrize(k)
        self.occ=4 if k==2 else 6
        self.labels=range(nt)
        # Create two raw score maps. Both are linear in the Gram entries.
        self.plus,self.minus=self.rawmaps()
    def rawmaps(self):
        d,k,S=self.d,self.k,self.split
        ncols=self.sym.shape[0]
        i=np.arange(S)
        j=(i%16 if k==4 else 0)
        x=(i>>4)%64+4 if k==4 else i%16+2
        y=(i>>10)%64+4 if k==4 else (i>>4)%16+2
        e=(i>>(16 if k==4 else 8))&1
        u=np.arange(self.count-S)
        r=u%16 if k==4 else 0
        f=(u>>4)%64+4 if k==4 else u%16+2
        def term(row,t,a,b,val=1):
            c=t*d*d+a*d+b
            c=np.broadcast_to(c,row.shape)
            return scatter((self.count,ncols),(row,c),val)
        pp=term(i,j,x,y)
        mm=term(i,j,x,y,e)
        for a in range(k):
            pp+=term(i,j,a,x)+term(i,j,a,y)
            for b in range(k): pp+=term(i,j,a,b)
            if k==4: cf= ((u>>(10+a))&1)+((u>>(14+a))&1)
            else: cf=2*((u>>(4+a))&1)
            mm+=term(S+u,r,a,f,cf)
            for b in range(a):
                bit=(c2(a)+b) if k==4 else 0
                mm+=term(S+u,r,a,b,2*((f-k)>>bit&1) if k==4 else 2*((u>>6)&1))
        pp.eliminate_zeros();mm.eliminate_zeros()
        return pp/self.den,mm/self.den
    def table(self,G,t):
        H=self.sym@G.reshape(-1)
        return t*(self.plus@H)-self.minus@H
    def matrix(self,y,t):
        B=self.sym.T@(t*(self.plus.T@y)-self.minus.T@y)
        B=B.reshape(self.nt,self.d,self.d)
        return (B+B.transpose(0,2,1))/2
    def batch(self,cuts,t):
        G=np.zeros((self.nt,self.d,self.d,len(cuts)))
        for i,(j,z) in enumerate(cuts):
            G[j,:,:,i]=np.outer(z,z)/1e6
        H=self.sym@G.reshape(-1,len(cuts))
        return np.ascontiguousarray(t*(self.plus@H)-self.minus@H)

def c2(i):return i*(i-1)//2
def eigcuts(G,k,limit=-1e-10):
    val,V=np.linalg.eigh(G)
    out=[]
    for typ,i in zip(*np.where(val<limit)):
        z=np.rint(1000*V[typ,:,i]).astype(int)
        out.append((float(val[typ,i]),k,int(typ),z.tolist()))
    return sorted(out)
class HF6:
    def __init__(self):
        self.lut,self.links,self.labels,self.aut=sixdata()
        self.den=7;self.d=6;self.nt=964
        self.ij=np.array(hs.E).T
        self.transforms=[np.array([reindex(hs.E,p) for p in perms]) for perms in self.aut]
        self.mapper=sparse.block_diag([np.bincount((np.arange(15)+15*action).ravel(),minlength=225).reshape(15,15)/len(action) for action in self.transforms],format='csr')
        self.mapper.eliminate_zeros()
        self.base=(np.arange(32768)[:,None]>>np.arange(15)&1).astype(float)
    def design(self,x):
        # map each row to the masses and mean link adjacency over all 6-root types.
        x=x.astype('i4').ravel()
        i=np.repeat(np.arange(len(x))//7,16)
        j=np.repeat((x>>15)*16,16)+np.tile(np.arange(16),len(x))
        vals=np.column_stack([np.ones(len(x)),self.base[x&32767]]).ravel()/7
        A=sparse.coo_matrix((vals,(i,j)),shape=(len(x)//7,964*16)).tocsr()
        A.eliminate_zeros()
        return A
    def matrix(self,y,t):
        y=y.reshape(964,16)
        links=(self.mapper.T@y[:,1:].ravel()).reshape(964,15)
        G=np.zeros((964,6,6))
        G[:,self.ij[0],self.ij[1]]=links
        return t*y[:,0,None,None]-G-G.transpose(0,2,1)
    def table(self,G,t):
        vals=(self.mapper@G[:,self.ij[0],self.ij[1]].ravel()).reshape(964,15)
        return np.column_stack([t*G.sum(axis=(1,2)),-2*vals]).ravel()
    def batch(self,cuts,t):
        col=[];row=[];data=[]
        for i,(j,z) in enumerate(cuts):
            v=np.array(z)/1000
            x=np.outer(v,v)
            a=-2*x[self.ij[0],self.ij[1]]
            vals=np.r_[t*v.sum()**2,a[self.transforms[j]].mean(axis=0)]
            row.extend(j*16+np.arange(16));col.extend([i]*16);data.extend(vals)
        return sparse.coo_matrix((data,(row,col)),shape=(964*16,len(cuts))).tocsc()
def build_matrix(f,n):
    return sparse.coo_matrix((np.ones(f.size),(np.repeat(np.arange(len(f)),f.shape[1]),f.ravel())),shape=(len(f),n)).tocsr()
class Data:
    def __init__(self,h,roots=(2,4,6)):
        self.h=h
        self.Op={};self.design={}
        for k in roots:
            X=features(h,k)
            if k==2:
                Y=np.zeros((len(h),640),'u2')
                cpu('counts16',len(h),2520,X,640,Y)
                self.design[k]=sparse.csr_matrix(Y,dtype=float)
            if k==4:self.design[k]=build_matrix(X,393216)
            if k==6:
                self.Op[k]=HF6()
                self.design[k]=self.Op[k].design(X)
            else:self.Op[k]=Mixed(k)
        self.df=features(h,5)
        self.weights=build_matrix(self.df,32768)
    def price(self,dual,t):
        costs=[]
        for k,p in self.Op.items():
            B=p.matrix(self.design[k].T@dual,t)
            costs+=eigcuts(B,k)
        return sorted(costs)
    def columns(self,cuts,t):
        parts=[];order=[]
        for k,p in self.Op.items():
            ik=[i for i,(j,_,_) in enumerate(cuts) if j==k]
            for l in range(0,len(ik),12):
                ix=ik[l:l+12]
                tab=p.batch([cuts[i][1:] for i in ix],t)
                parts.append(sparse.csc_matrix(self.design[k]@tab))
                order+=ix
        return sparse.hstack(parts,format='csc')[:,np.argsort(order)]
if __name__=='__main__':
    h,L,n,s=scores()
    top=np.argsort(-n/s)[:8000]
    h=h[top]
    print("start",flush=True)
    data=Data(h)
    print([(k,a.shape,a.nnz) for k,a in data.design.items()],flush=True)
    rng=np.random.default_rng(701)
    dual=rng.exponential(size=len(h));dual/=dual.sum()
    t=.5573
    for k,p in data.Op.items():
        v=rng.normal(size=(p.nt,p.d))
        G=np.einsum('bi,bj->bij',v,v)
        A=data.design[k]
        B=p.matrix(A.T@dual,t)
        lhs=dual@(A@p.table(G,t))
        rhs=(B*G).sum()
        print(k,lhs,rhs)
        assert abs(lhs-rhs)<1e-10
    cost=data.price(dual,t)
    print('costs',len(cost),cost[0])
    cuts=[(k,j,z) for _,k,j,z in cost[:10]]
    X=data.columns(cuts,t)
    print('columns',dual@X)
