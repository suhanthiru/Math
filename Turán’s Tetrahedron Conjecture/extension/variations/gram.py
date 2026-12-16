from variations import *
import struct
from itertools import chain
libg=ct.CDLL(str(DIR/('gram.dll' if os.name=='nt' else 'gram.so')))
libg.initialize()
def gc(name,*args):
    getattr(libg,name)(*(ptr(a) if isinstance(a,np.ndarray) else int(a) for a in args))
class Block:
    def __init__(self,b,offset,goff):
        self.k,self.j,self.n,self.d=k,j,n,d=struct.unpack_from("<4i",b,offset)
        self.den={1:70,3:105,5:21}[k]
        mask=self.masks=np.frombuffer(b,'<i4',n,offset+16)
        self.V=np.frombuffer(b,'<i4',n*d,offset+16+4*n).reshape(n,d)/5e7
        self.next=offset+16+4*n*(1+d)
        self.m=m=(7+k)//2
        root=colex(k,3)
        alltrip=colex(m,3)
        inv=self.inv=np.full(1<<len(alltrip),-1,'i4')
        for tail in permutations(range(k,m)):
            inv[bitperm(reindex(alltrip,tuple(range(k))+tail),mask)]=np.arange(n)
        assert (inv[mask]==np.arange(n)).all()
        perms=[]
        translations=self.trans={}
        for p in permutations(range(k)):
            bit=bitperm(reindex(root,p),j)
            g=bitperm(reindex(alltrip,p+tuple(range(k,m))),mask)
            if bit not in translations:translations[bit]=g>>len(root)
            if bit==j:perms.append(inv[g])
        perms=self.aut=np.array(perms,'i4')
        assert np.all(np.sort(perms,axis=1)==np.arange(n))
        base=np.arange(n*n,dtype='i4').reshape(n,n)
        v=np.minimum(base,base.T)
        for p in perms[1:]:
            np.minimum(v,n*p[:,None]+p,out=v)
            np.minimum(v,n*p+p[:,None],out=v)
        uni=np.unique(v)
        self.ix=ix=np.searchsorted(uni,v).astype('i4')
        self.go=goff;self.size=len(uni);self.end=goff+self.size
        self.mult=np.bincount(ix.ravel())
        self.by_orbit=np.argsort(ix.ravel(),kind='stable').astype('i4')
        self.offset=np.r_[0,self.mult.cumsum()]
        self.i0=uni//n
        self.j0=uni%n
    def vals(self,gram):
        return np.bincount(self.ix.ravel(),gram.ravel())/(self.mult*self.den)
    def entries(self,h):
        i=h-self.go
        assert i.min()>=0 and i.max()<self.size
        return self.mult[i]
    def csr(self,h):
        # Column index is the flattened ordered Gram entry.
        n=h.shape[0]
        R=sparse.csr_matrix((np.ones(self.n**2)/(self.mult[self.ix.ravel()]*self.den),(self.ix.ravel(),np.arange(self.n**2))),shape=(self.size,self.n**2))
        A=h[:,self.go:self.end]@R
        A.sort_indices()
        return A
class Atlas:
    def __init__(self):
        b=(ROOT/'correia'/'cert.bin').read_bytes()
        off=40960;idx=0
        self.blocks=[]
        p1=np.zeros((8,8),'u4')
        p3=np.zeros((2,512,512),'u4')
        p5=np.zeros((1024,1024),'u8')
        q5=[];size=0
        for l in range(26):
            a=Block(b,off,idx)
            if a.k==1:
                codes=(a.masks&7).astype(int)
                codes=np.bitwise_count(codes).astype(int)+4*(a.masks>>3)
                p1[codes[:,None],codes]=idx+a.ix
            if a.k==3:
                i=a.inv[a.j::2]
                p3[a.j]=idx+a.ix[i[:,None],i]
            if a.k==5:
                s=np.arange(a.n,dtype='u8')
                for j,ids in a.trans.items():
                    p5[j,ids]=((size+a.n*s)<<10)+s
                q5.append(idx+a.ix.ravel())
                size+=a.n*a.n
            self.blocks.append(a)
            idx=a.end;off=a.next
        assert off==len(b)
        self.size=idx
        self.lut={1:(p1,),3:(p3,),5:(p5,np.concatenate(q5).astype('u4'))}
    def eval(self,h,k):
        h=np.ascontiguousarray(h,'u8')
        out=np.empty((len(h),{1:70,3:105,5:21}[k]),'u4')
        gc("grams"+str(k),len(h),h,out,*self.lut[k])
        return out
    def flags(self,h):
        return np.column_stack([self.eval(h,k) for k in (1,3,5)])
    def sparse(self,h):
        return build_matrix(self.flags(h),self.size)
    def table(self,values=None):
        if values is None:values=[a.V for a in self.blocks]
        return np.concatenate([a.vals(V@V.T) for a,V in zip(self.blocks,values)])
    def test(self,h,L):
        t=self.table()
        for j,k in enumerate((1,3,5)):
            err=0
            for o in range(0,len(h),25000):
                x=self.eval(h[o:o+25000],k)
                err=max(err,np.abs(rows(x,t)-L[o:o+25000,j]).max())
            print("Gram",k,err)
            assert err<1.e-10
if __name__=="__main__":
    t=time.monotonic()
    a=Atlas()
    print('atlas',a.size,'time',time.monotonic()-t,flush=True)
    h,L,n,d=scores()
    a.test(h,L)
    top=np.argsort(-n/d)[:6700]
    B=a.sparse(h[top])
    print('test passed in',time.monotonic()-t,'nnz',B.nnz,'events',np.unique(B.indices).size,flush=True)
    for j,b in enumerate(a.blocks):
        A=b.csr(B)
        ri=np.repeat(np.arange(A.shape[0]),np.diff(A.indptr))
        idx=A.indices//b.n
        groups=np.unique((ri*b.n+idx))
        counts=np.bincount(groups%b.n,minlength=b.n)
        print(j,b.n,b.d,b.size,A.nnz,len(groups),np.count_nonzero(counts),np.max(counts),round(np.square(counts/1000).sum(),3),flush=True)
