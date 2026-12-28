"""Three-replica integer moments in expectation coordinates, balanced factors."""
from itertools import permutations,product,combinations_with_replacement
from functools import cache
from math import comb,prod,gcd
import numpy as np
import flint
from time import perf_counter
P=tuple(permutations(range(3)))
I=0;F=P.index((2,1,0))
z3=(1,-1,-1,1,1,-1)

def mul(p,q):return tuple(p[j] for j in q)
def inv(p):return tuple(p.index(i) for i in range(len(p)))
@cache
def perm(d):
    T=np.eye(d**3,dtype=np.int64).reshape([d]*6)
    return np.array([T.transpose(inv(p)+(3,4,5)).reshape(d**3,d**3) for p in P])
@cache
def dual(d):
    V=perm(d).reshape(6,-1)
    A=V@V.T
    S=np.array(([17,1,1,-7,-7,1] if d==2 else [7,-3,-3,2,2,-3]),np.int64)
    B=np.array([[S[P.index(mul(inv(p),q))] for q in P] for p in P])
    D=144 if d==2 else 120
    assert np.array_equal(A@B@A,D*A)
    assert np.array_equal(A@B,B@A)
    assert np.array_equal(B@A@B,D*B)
    return B
@cache
def frames(d,pt):
    t=np.eye(d**3,dtype=np.int64).reshape(d,d,d,-1)
    if not pt:
        s=[t[0,0,0][:,None]]
        if d==3:s.append(sum(x*t[p] for x,p in zip(z3,P))[:,None])
        a,b,c=t[1,0,0],t[0,1,0],t[0,0,1]
        s.append(np.stack([a-b,a+b-2*c],axis=1))
    else:
        s=[t[0,0,1][:,None]]
        if d==3:s.append((t[0,1,2]-t[1,0,2])[:,None])
        a=sum(t[i,0,i] for i in range(d))
        b=sum(t[0,i,i] for i in range(d))
        s.append(np.stack([a+b,a-b],axis=1))
    return s
def rule(u,v,pt):
    x=[0,1,2];y=[3,4,5]
    if pt:x[-1],y[-1]=y[-1],x[-1]
    h=u+v
    if sum(h[i]=='a' for i in x)<2:h=h.translate(str.maketrans("ab","ba"))
    f=sum(h[i]=='a' for i in x)
    assert f==sum(h[i]=='a' for i in y)
    return f,inv(sorted(x,key=h.__getitem__)+sorted(y,key=h.__getitem__))
@cache
def local(d,pt,re,h):
    V=perm(d).reshape([6]+[d]*6).transpose((0,)+tuple(i+1 for i in re)).reshape(6,d**3,d**3)
    W=frames(d,pt)[h]
    X=(W.T@V@W).transpose(1,2,0)
    return X@dual(d)
def kron(L):
    a=L[0]
    for x in L[1:]:a=np.kron(a,x)
    return a
def gcdrow(A):
    return np.gcd.reduce(abs(A.ravel()))
def mat(A):
    return flint.fmpz_mat(A.tolist())
def ar(A):
    return np.array(A.tolist(),dtype=np.int64)
def nub(A):
    # integer row basis after elimination
    R,d,p=mat(A).rref()
    Y=ar(R)[:p]
    return Y//np.gcd.reduce(abs(Y),axis=1)[:,None]
def null(A):
    V,n=mat(A).nullspace()
    Y=np.asarray([[int(V[i,j]) for j in range(n)] for i in range(A.shape[1])],dtype=object)
    return np.asarray(Y//np.array([gcd(*col) for col in Y.T],object),np.int64)
def covsort(f,g,u):
    if f>=2:return f,tuple(g),u
    p=(2,1,0)
    def rev(j):return P.index(mul(p,mul(P[j],p)))
    return 3-f,tuple(map(rev,g)),rev(u)

class Rungs:
    def __init__(self,k):
        self.k=k
        self.D=120**k*144
        self.M=6**(k+1)
        self.rows={}
        self.reps=[]
        self.ids={}
        self.orbs={}
        n=0
        for f in (2,3):
            G=[p for p in P if f==3 or p[2]==2]
            a=np.indices((6,)*(k+1),dtype=np.int32).reshape(k+1,-1).T
            labels=np.arange(self.M,dtype=np.int32)
            q=6**np.arange(k,-1,-1)
            for p,r in product(G,G):
                m=[mul(p,mul(x,r)) for x in P]
                for h in [m,list(map(inv,m))]:
                    y=np.array([P.index(x) for x in h])[a]
                    y[:,:k].sort(axis=1)
                    labels=np.minimum(labels,y@q)
            u,v=np.unique(labels,return_inverse=True)
            self.ids[f]=n+v
            self.reps.extend((f,tuple(s)) for s in a[u].tolist())
            n+=len(u)
        self.N=n
        self.eye=np.eye(n,dtype=np.int64)
        self.index={f:i.reshape((6,)*(k+1)) for f,i in self.ids.items()}
        self.eq=self.equalities()
        self.R=null(self.eq)
        self.normal=self.read(3,[0]*k,0)
        self.purity=self.read(2,[0]*k,F)
    def read(self,f,g,u):
        f,g,u=covsort(f,g,u)
        return self.eye[self.index[f][g+(u,)]]
    def equalities(self):
        X=[]
        for f in (2,3):
            for s in combinations_with_replacement(range(6),self.k):
                X.append(sum(a*self.read(f,s,i) for i,a in enumerate(z3)))
        # Last b in f=1,2 may be replaced by a in f+1, inserting at first slot.
        # Surviving two colors have identical order after the cyclic relabeling.
        h=(1,2,0)
        b=P.index((1,0,2));a=P.index((0,2,1))
        for f in (0,1,2):
            for j in range(self.k+1):
                for u,p in enumerate(P):
                    v=P.index(mul(h,mul(p,inv(h))))
                    X.append(self.read(f,[b]*j+[0]*(self.k-j),u)-self.read(f+1,[a]*j+[0]*(self.k-j),v))
        return nub(np.array(X))
    def target(self,j,s=1):
        n=self.k
        q=sum(comb(j,i)*(-1)**i*2**(j-i)*self.read(2,[F]*i+[0]*(n-i),F) for i in range(j+1))*comb(n,j)
        return q-comb(n-1,j)*self.purity-s*comb(n-1,j-1)*(2*self.purity-self.normal)
    def model(self,u=1,v=2):
        # a=b with one Schmidt pair and k-1 identical spectator lines. Scale v^3*k.
        def power(p):
            if p==0:return v**3
            if p in [3,4]:return u**3+(v-u)**3
            return v*(u*u+(v-u)**2)
        return np.array([sum(power(P.index(mul(inv(P[t[-1]]),P[x]))) for x in t[:-1]) for f,t in self.reps],np.int64)
    def block(self,rows,pt,phys,q):
        k=self.k
        z=prod(frames(3,pt)[h].shape[1] for h in phys)*frames(2,pt)[q].shape[1]
        V=np.zeros((z*len(rows),z*len(rows),self.N),np.int64)
        for i,u in enumerate(rows):
            for j,v in enumerate(rows):
                f,re=rule(u,v,pt)
                L=[local(3,pt,re,h) for h in phys]+[local(2,pt,re,q)]
                # signed integer numerator for the map in expectation coordinates
                assert prod(int(abs(x).max()) for x in L)*self.M<2**62
                Z=kron(L).reshape(z*z,self.M)
                U=V[i*z:i*z+z,j*z:j*z+z]
                # orbit sum (int64 via sorted segmented sums)
                if f not in self.orbs:
                    g=np.argsort(self.ids[f]);s,a=np.unique(self.ids[f][g],return_index=True)
                    self.orbs[f]=(g,s,a)
                g,s,a=self.orbs[f]
                U[:,:,s]=np.add.reduceat(Z[:,g],a,axis=1).reshape(z,z,-1)
        assert np.array_equal(V,V.transpose(1,0,2))
        return V//gcdrow(V) if np.any(V) else V
    def keys(self):
        for rows,pt in [(('aaa',),0),(('aab',),0),(('aab',),1),(('aaa','abb'),1)]:
            for p in combinations_with_replacement(range(3),self.k):
                for b in range(2):yield rows,pt,p,b
if __name__=='__main__':
    D=Rungs(4)
    print(D.N,len(D.eq),D.R.shape)
    for b in [D.model(),D.model(1,3),D.model(0,1)]:
        print(D.normal@b,D.purity@b,max(abs(D.eq@b)),[D.target(j)@b for j in range(1,5)])
    t=perf_counter();a=0
    for h in D.keys():
        X=D.block(*h)
        assert np.linalg.eigvalsh(X@D.model()).min()>-1.e-5
        a=max(a,int(abs(X).max()))
    print("max",a,"secs",perf_counter()-t)
