"""Tomar level-2 zonal kernel with a nonnegative degree-nine multiplier.
For a proof, check exact or enclosed arithmetic separately. Here we explore in binary64.
"""
from pathlib import Path
from fractions import Fraction
from itertools import combinations,combinations_with_replacement
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import math, sys, ctypes, time
from atoms import BASE, np, cuts, offsets, published, local
sys.path.insert(0, str(BASE.parent/'universal'))
from zones import read_data
SQ=math.sqrt(2)
def union_terms(k):
    sets=[s for m in range(3) for s in combinations(range(k),m)]
    return [(a,b) for a,b in combinations_with_replacement(sets,2) if len(set(a)|set(b))==k]
def groups(k):
    def pad(a): return (a[0],a[-1]) if len(a) else (0,0)
    return np.array([(*pad(a),*pad(b),len(a),len(b)) for a,b in union_terms(k)],np.int32)

@dataclass
class Block:
    lam:tuple
    basis:list
    pos:int
    def __post_init__(self):
        self.dim=len(self.basis)
        self.i,self.j=np.triu_indices(self.dim)
        self.scale=np.where(self.i==self.j,1.,SQ)
        self.size=len(self.i)
        self.sl=slice(self.pos,self.pos+self.size)
        self.end=self.pos+self.size
    def mat(self,u):
        M=np.zeros(u.shape[:-1]+(self.dim,self.dim),dtype=u.dtype)
        M[...,self.i,self.j]=M[...,self.j,self.i]=u[...,self.sl]/self.scale
        return M
    def vec(self,M):
        return M[...,self.i,self.j]*self.scale

class Kernel:
    def __init__(self,d1=14,d2=20,radials=0,low=0):
        assert 0<=low<=d1<=d2 and d2<=48 and d1<=26
        self.d1=d1; self.d2=d2
        if d1>18 or low:
            from highzones import read_data as extended
            polys=extended(d1,low)
            if low:polys.update(read_data(0))
        else:polys=read_data(d1)
        self.blocks=[]
        self.pos={}
        self.scale={}
        self.n=0
        po=[0]; mons=[]; ent=[[] for _ in range(9)]
        for a,b in sorted({k[:2] for k in polys}):
            ws=range(b%2,a-b+1,2)
            assert ws
            idx={}
            for i in ws:
                val=sum(v for (r,s,t,u),v in polys[a,b,i,i].items() if s==t==0)
                # divide all frame cross-products by 4 and normalize directions
                # at the maximum of ((1+t)/2)^(a-i)((1-t)/2)^(b+i).
                x=(a-i)/max(a+b,1)
                self.scale[a,b,i]=(float(val)*x**(a-i)*(1-x)**(b+i))**(-0.5)
            for i in ws:
                for j in ws:
                    idx[i,j]=len(po)-1
                    for e,v in polys[a,b,max(i,j),min(i,j)].items():
                        h,l,m,k=e if i>=j else (e[0],e[2],e[1],e[3])
                        extra=[a-i-h-m,b+i-l-k,a-j-h-l,b+j-m-k]
                        assert all(z>=0 and z%2==0 for z in extra)
                        f=[h,l,m,k]+[z//2 for z in extra]
                        mons.append((float(v)*self.scale[a,b,i]*self.scale[a,b,j],
                                     [s*(d1+1)+t for s,t in enumerate(f)]))
                    po.append(len(mons))
            tup=[]
            if a==0:tup.append((0,0,0))
            if b==0:tup.append((1,0,0))
            # Optional truncation for finite-angle supports, where all
            # powers above degree r-1 are redundant on the r angles.
            count=1+(d2-a-b)//2
            if radials:count=min(count,radials)
            tup.extend((2,j,i) for j in range(count) for i in ws)
            block=Block((a,b),tup,self.n)
            self.blocks.append(block)
            self.n=block.end
            for x,(l,r) in enumerate(zip(block.i,block.j)):
                c,p,i=tup[l]; e,q,j=tup[r]
                m=d2//2+1
                ent[c*3+e].append((block.pos+x,int(c==e),idx[i,j],idx[j,i],p,m+q,q,m+p,block.scale[x]))
        self.po=np.array(po,np.int32)
        self.mons=np.array(mons,dtype=[('c','f8'),('ind','u2',8)])
        self.eo=np.array([0]+list(np.cumsum(list(map(len,ent)))),np.int32)
        self.ent=np.array(sum(ent,[]),dtype=[(str(i),'i4') for i in range(8)]+[('f','f8')])
        self.grp={k:groups(k) for k in range(1,5)}
        self.lib=ctypes.CDLL(str(BASE/'scratch'/'rows.dll'))
        self.lib.rows.restype=None
        self.lib.rows.argtypes=[ctypes.c_size_t]*6+[ctypes.c_void_p]*7
        assert self.ent.itemsize==40 and self.mons.itemsize==24 and len(self.ent)==self.n
    def rows(self,k,X):
        X=np.asarray(X,dtype=float,order='C')
        assert X.ndim==2 and X.shape[1]==math.comb(k,2)
        G=self.grp[k]
        if k<4:
            x=np.ones((len(X),6))
            if k==2:x[:,0]=X[:,0]
            if k==3:x[:,[0,1,3]]=X
        else:x=X
        out=np.zeros((len(x),self.n))
        if len(X):self.lib.rows(len(X),self.n,self.d1,self.d2,len(G),len(self.po)-1,
                            *(t.ctypes.data for t in (x,G,self.po,self.mons,self.eo,self.ent,out)))
        return out
    def panels(self,xs,threads=4,chunk=300):
        ofs=offsets(xs)
        jobs=[(s,x[i:i+chunk],slice(o+i,o+min(i+chunk,len(x)))) for s,(x,o) in
              enumerate(zip(xs,ofs),1) for i in range(0,len(x),chunk)]
        with ThreadPoolExecutor(threads) as pool:
            for start in range(0,len(jobs),threads*2):
                j=jobs[start:start+threads*2]
                futures=[(s,sl,pool.submit(self.rows,s,x)) for s,x,sl in j]
                for s,sl,f in futures:
                    yield s,sl,f.result()
    def moment(self,xs,w,threads=4):
        u=np.zeros(self.n);u[0]=1
        for k,sl,A in self.panels(xs,threads):
            u+=np.einsum('i,ij->j',w[sl],A)
        return u
    def constraints(self,xs,F,eta=0,threads=4):
        """R = <A_s,F> + eta*b_s + 1_{s=1}. A rigorous dual needs R<=0
        everywhere, not just at the sampled xs. Its objective is F[0]."""
        assert eta>=0
        v=eta*cuts(xs);v[0]+=1
        for k,sl,A in self.panels(xs,threads):
            v[sl]+=np.einsum('ij,j->i',A,F)
        return v
    def assemble(self,xs,dtype='d',threads=4,aug=True):
        A=np.empty((sum(map(len,xs)),self.n+int(aug)),dtype=dtype)
        for k,sl,R in self.panels(xs,threads):A[sl,:self.n]=R
        if aug:A[:,-1]=cuts(xs)
        return A
    def spectrum(self,u,nworst=12):
        res=[]
        for b in self.blocks:
            M=b.mat(u)
            sc=1/np.sqrt(np.maximum(abs(M.diagonal()),1.e-20))
            e=np.linalg.eigvalsh(sc[:,None]*M*sc)
            res.append((e[0],b.lam,(e<-1.e-9).sum(),e[-1],M.diagonal().min()))
        print("neg",sum(z[2] for z in res),"blocks",sum(z[0]<-1.e-9 for z in res),flush=True)
        for e,l,n,h,a in sorted(res)[:nworst]:print("%-9s min %12.5g  #neg %3d max %9.4g min(diag) %10.4g"%(l,e,n,h,a),flush=True)

if __name__=="__main__":
    d1,d2=map(int,sys.argv[1:3])
    t0=time.perf_counter()
    K=Kernel(d1,d2)
    xs,w=published()
    print('kernel',d1,d2,'size',K.n,'source 14,18',w[0], 'cut',cuts(xs)@w,'setup',time.perf_counter()-t0)
    u=K.moment(xs,w)
    print('time',time.perf_counter()-t0)
    np.save(BASE/'scratch'/f'm{d1}-{d2}.npy',u)
    K.spectrum(u,20)
