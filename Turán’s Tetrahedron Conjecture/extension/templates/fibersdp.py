"""Find a Gram inequality for the link of a vertex on a layered law.
Experimental. m(X) is the number of entries in a 3x3 bipartite adjacency
matrix. i<j<k, matrices X=M_ij Y=M_ik Z=M_jk. Global reflection and
rotation are averaged.
"""
from fiber import *
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'.deps'))
import numpy as np,ctypes as ct
from scipy import sparse
import clarabel as cb
base=Path(__file__).resolve().parent
N=512
oracle=ct.CDLL(str(base/'fiberoracle.dll'))
oracle.price.argtypes=[ct.c_void_p]*3
oracle.price.restype=None
T=np.array([trans(x) for x in Z])
P=np.array([pop(x) for x in Z],float)
reflect=np.array([reindex(x,(0,2,1),(0,2,1)) for x in Z])
H=0.5*(P[:,None]+P)
def separate(S):
    assert S.flags.c_contiguous and S.dtype==np.float64 and S.shape==(2,N,N)
    u=np.empty((2,N,N),'i4');v=np.empty(u.shape,float)
    oracle.price(S.ctypes.data,u.ctypes.data,v.ctypes.data)
    return u,v
def features():
    m=np.arange(1024).reshape(-1,1)
    a=np.arange(3).reshape(1,-1)
    def at(i,j):
        return m>>(3*(i%3)+(j%3))&1
    sign=np.where(m<512,1,-1)
    row=at(a,a)+2*at(a,a+sign)+4*at(a,a-sign)
    col=at(a,a)+2*at(a+sign,a)+4*at(a-sign,a)
    R=np.eye(8)[row].transpose(1,0,2)
    C=np.eye(8)[col].transpose(1,0,2)
    F={'r':R,'c':C,'u':R.sum(0,keepdims=True),'v':C.sum(0,keepdims=True)}
    F['w']=np.concatenate((R,C),axis=2)
    F['s']=F['w'].sum(0,keepdims=True)
    z=at(a,a)+2*at(a,a+sign)+4*at(a+sign,a)+8*at(a+sign,a+sign)
    F['b']=np.eye(16)[z].transpose(1,0,2)
    F['d']=np.eye(10)[P[m.ravel()%512].astype(int)][None]
    F['p']=np.stack([at(a,a+j*sign).sum(1) for j in (0,1,2)],axis=1)[None].astype(float)
    for k in tuple(F):
        F[k.upper()]=F[k]*sign[None,:,:]
    return F
class Block:
    def __init__(self,F):
        self.F=F
        m=self.dim=F.shape[2]
        self.j,self.i=np.tril_indices(m)
        self.factor=np.where(self.i==self.j,1.,np.sqrt(2))
        self.size=len(self.i)
    def unpack(self,x):
        A=np.zeros((self.dim,self.dim))
        A[self.i,self.j]=A[self.j,self.i]=x/self.factor
        return A
    def table(self,V):
        U=np.zeros((2,512,512))
        for r in self.F:
            for s in (0,1):
                A=r[:512]@V@r[512*s:512*(s+1)].T
                B=r[512:]@V@r[512*(1-s):512*(2-s)].T
                U[s]+=.5*(A+B[reflect][:,reflect])
        return U
    def gram(self,s,x,y,z):
        B=np.zeros((len(x),self.dim,self.dim))
        for i,j,v in ((x,y,0*s),(T[x],z,s),(T[y],T[z],s)):
            for a,b in ((i,j+v*512),(reflect[i]+512,reflect[j]+(1-v)*512)):
                for r in self.F:B+=r[a,:,None]*r[b,None,:]
        return .25*(B[:,self.i,self.j]+B[:,self.j,self.i])*self.factor
def solve(A,b,blocks,penalty):
    n=len(b)
    d=np.concatenate([u.i==u.j for u in blocks]).astype(float)
    c=np.r_[1.,penalty*d]
    K=sparse.vstack((sparse.hstack((-np.ones((n,1)),A),format='csc'),
                   sparse.hstack((sparse.csc_matrix((len(d),1)),-sparse.eye(len(d))),format='csc')),format='csc')
    cones=[cb.NonnegativeConeT(n)]+[cb.PSDTriangleConeT(B.dim) for B in blocks]
    opts=cb.DefaultSettings()
    opts.verbose=False
    opts.max_threads=1
    opts.tol_gap_abs=opts.tol_gap_rel=opts.tol_feas=1.e-9
    B=np.r_[-b,np.zeros(len(d))]
    sol=cb.DefaultSolver(sparse.csc_matrix((len(c),len(c))),c,K,B,cones,opts).solve()
    x=np.asarray(sol.x)
    Q=[];j=1
    for u in blocks:
        q=u.unpack(x[j:j+u.size])
        Q.append(q);j+=u.size
    return x[0],Q,x[1:],np.array(sol.z[:n]),str(sol.status)
def probe(tag='ru',count=30,top=280):
    F=features()
    blocks=[Block(F[j]) for j in tag]
    K=np.zeros((2,N,N))+H
    rng=np.random.default_rng(208)
    rows=np.zeros((0,4),int)
    A=sparse.csc_matrix((0,sum(u.size for u in blocks)))
    b=np.empty(0)
    e=0.
    y=None
    save='fiber-'+tag
    for it in range(count):
        u,v=separate(K)
        log('oracle',it,'peak',v.max(),'gaps',np.sum(v>e+1.e-7),'K',len(b))
        if v.max()<e+1.e-7:break
        vn=v+rng.random(v.shape)*1.e-9
        ids=np.argpartition(-vn.ravel(),top)[:top]
        which=np.flatnonzero(v.ravel()>e+1.e-7)
        if len(which)>top:
            take=rng.choice(which,top//2,replace=False)
            ids=np.unique(np.r_[ids,take])
        else:ids=which
        s,x,y0=np.unravel_index(ids,u.shape)
        z=u[s,x,y0].astype('i8')
        cols=np.c_[s,x,y0,z]
        if y is not None and len(rows)>2400:
            keep=y>1.e-8
            keep[-top:]=True
            rows=rows[keep];A=A[keep];b=b[keep]
        add=np.concatenate([q.gram(s,x,y0,z) for q in blocks],axis=1)
        h=P[x]+P[y0]+P[z]
        if it:
            assert np.max(abs(add@vec+h-v[s,x,y0]))<1.e-7
        rows=np.vstack((rows,cols))
        A=sparse.vstack((A,sparse.csc_matrix(add)),format='csc');b=np.r_[b,h]
        e,V,vec,y,status=solve(A,b,blocks,1.e-7)
        K=np.ascontiguousarray(sum(f.table(g) for f,g in zip(blocks,V))+H)
        log('result',status,'trial',e,'active',sum(y>1.e-8),'tr',np.sum([g.trace() for g in V]))
        np.savez(save+'.npz',vec=vec,y=y,rows=rows,e=e)
if __name__=='__main__':probe(sys.argv[1],*map(int,sys.argv[2:]))
