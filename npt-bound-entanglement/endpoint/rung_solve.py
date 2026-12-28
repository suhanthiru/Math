"""Find and exactly round three-slot duals for the graded inequalities."""
from rungs import *
from collections import defaultdict
import scipy.linalg as la
def tri(d): return d*(d+1)//2
class Project:
    def __init__(self,G,N):
        off=0;L=defaultdict(list)
        for i,(l,lab,n) in enumerate(G):
            L[n].append(np.arange(off,off+tri(n)))
            off+=tri(n)
        self.ops=[];self.id=np.zeros(N);self.off=off
        for n,ids in L.items():
            i,j=np.tril_indices(n)
            a=np.zeros((n,n),int)
            a[i,j]=a[j,i]=np.arange(tri(n))
            ids=np.array(ids)
            self.id[ids[:,i==j]]=1
            self.ops.append((n,ids[:,a],np.where(np.eye(n),1.,sqrt(.5)),i,j,
                             ids,np.where(i==j,1.,sqrt(2))))
    def __call__(self,v,info=False):
        y=v.copy()
        low=np.inf
        for n,a,f,i,j,ids,b in self.ops:
            Z=v[a]*f
            t,U=np.linalg.eigh(Z)
            low=min(low,np.min(t))
            if not info:
                H=(U*np.maximum(t,0.)[:,None,:])@U.swapaxes(1,2)
                y[ids]=H[:,i,j]*b[None,:]
        if info:return low
        return y


from pathlib import Path
from math import sqrt
import pickle
def raw(k):
    D=Rungs(k);path=Path("work","rungs%d.pkl"%k)
    path.parent.mkdir(exist_ok=True)
    if path.exists():
        with path.open("rb") as f:M=pickle.load(f)
    else:
        M=[D.block(*h) for h in D.keys()]
        with path.open("wb") as f:pickle.dump(M,f,protocol=5)
    return D,M

def prep(k,sharp=True):
    D,M=raw(k);G=[];U=[];H=[];t=perf_counter()
    z=D.model()
    if sharp:z=z+D.model(1,3)+D.model(0,1)
    for i,(key,X) in enumerate(zip(D.keys(),M)):
        K=null(X@z)
        if not K.size:continue
        Y=(X@D.R).transpose(2,0,1)
        assert len(K)**2*int(abs(K).max())**2*int(abs(Y).max())<2**60
        T=K.T@Y@K
        if not T.any():continue
        n=K.shape[1]
        # select independent rows modulo the common kernel
        A=T.reshape(-1,n)
        r,h,s=mat(A).rref()
        cols=[next(j for j in range(n) if r[x,j]) for x in range(s)]
        K=K[:,cols]
        T=K.T@Y@K
        assert T.size
        b=len(cols);a,c=np.tril_indices(b)
        V=T[:,a,c].T
        G.append((i,key,b));U.append(K)
        H.append(V*np.where(a==c,1,2)[:,None])
    A=np.vstack(H)
    print("blocks",len(G),"max",max(g[-1] for g in G),"matrix",A.shape,abs(A).max(),"time",perf_counter()-t,flush=True)
    return D,G,U,H,A
def numerical(data):
    D,G,U,H,A=data
    Hscale=[]
    for x,(_,_,d) in zip(H,G):
        i,j=np.tril_indices(d)
        v=np.where(i==j,1.,sqrt(.5))
        Hscale.append(v*sqrt(d)/la.norm(x*v[:,None]))
    scale=np.concatenate(Hscale)
    B=scale[:,None]*A
    R,s,V=la.svd(B,full_matrices=False)
    m=s>s[0]*1.e-10
    p=Project(G,len(B))
    print("rank",m.sum(),"condition",s[0]/min(s[m]),flush=True)
    return scale,R[:,m],s[m],V[m],p
def test(data,M,j=2,sharp=1,nsteps=5000,shift=.0001):
    D,G,U,H,A=data
    scale,R,s,V,p=M
    target=D.target(j,sharp)@D.R
    w=R@((V@target)/s)
    z=la.norm(w)/len(w)**.5
    print("j",j,"sharp",sharp,"target error",la.norm((w*scale)@A-target),"scale",z,flush=True)
    w/=z;w-=shift*(R@(R.T@p.id))
    y=w.copy()
    start=perf_counter()
    for i in range(nsteps+1):
        a=p(y)
        b=2*a-y
        v=b+w-R@(R.T@b)
        d=v-a
        if i in (0,5,25,100,500,1000,2000,4000,nsteps) or i%5000==0:
            low=p(v,True)
            print(i,"res",la.norm(d),"least",low,"drift",la.norm(y),"time",perf_counter()-start,flush=True)
            if low>-.8*shift:
                print("fit",flush=True)
                return (v+shift*p.id)*scale*z
        y+=1.75*d
    return None
if __name__=='__main__':
    import sys
    d=prep(int(sys.argv[1]),int(sys.argv[2])!=0)
    M=numerical(d)
    for j in range(1,d[0].k):
        test(d,M,j,int(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 500)
