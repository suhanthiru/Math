"""Three-slot moment tests for the inside sector of the coupled row gap."""
from rungs import *
from itertools import combinations
I=0
s01=P.index((1,0,2))
s02=P.index((2,1,0))
s12=P.index((0,2,1))
def reord(t):
    if t==2:return (0,2,4,3,5,1)
    return (0,1,5,3,4,2) if t==1 else (0,1,2,3,4,5)
class RowMom:
    def __init__(self,m,orth=True):
        self.m=m
        self.k=m+2
        self.M=6**self.k
        self.orbs={}
        self.ids={}
        self.rep=[]
        a=np.indices((6,)*self.k,dtype=np.int32).reshape(self.k,-1).T
        q=6**np.arange(self.k-1,-1,-1)
        n=0
        for f in (0,1):
            labels=np.arange(self.M,dtype=np.int32)
            for p,r in product(range(6) if f else [I,s01],[I,s12] if f else [I,s01]):
                M=[mul(P[p],mul(x,P[r])) for x in P]
                for h in [M] if f else [M,list(map(inv,M))]:
                    y=np.array([P.index(x) for x in h])[a]
                    y[:,1:-1].sort(axis=1)
                    labels=np.minimum(labels,y@q)
            u,v=np.unique(labels,return_inverse=True)
            self.ids[f]=(v+n).reshape((6,)*self.k)
            self.rep.extend((f,tuple(y)) for y in a[u].tolist())
            n+=len(u)
        self.N=n
        self.eye=np.eye(n,dtype=np.int64)
        self.normal=self.read(0,[I]*self.k)
        self.gram=self.read(0,[0]+[s02]*(m+1))
        self.det=self.read(1,[0]*self.k)-self.read(1,[s12]+[0]*(m+1))
        self.orth=self.gram+self.det
        self.energy=self.select(0,s02,0)-self.select(1,s12,1)
        self.w=self.select(0,s01,1)
        # energy is scaled by 2**(m+1), w by 2**(m+2)
        self.eq=self.rels(orth)
        self.R=null(self.eq)
    def read(self,f,x):
        return self.eye[self.ids[f][tuple(x)]]
    def select(self,f,s,dist):
        E=0
        for j in range(self.m+1):
            for i in range(dist+1):
                for q in range(2):
                    E=E+comb(self.m,j)*(-1)**(i+q)*self.read(f,[s*i]+[s]*j+[0]*(self.m-j)+[s*q])
        return E*(2-dist)
    def rels(self,orth):
        # local alternating relation on every qubit
        a=[]
        # The representatives alone may not preserve alternating signs
        # under label symmetry. Use all choices with the central sites sorted.
        for f in range(2):
            for j in set([0,self.k-1]+([1] if self.m else [])):
                for x in product([-1] if j==0 else range(6),combinations_with_replacement(range(6),self.m-int(j==1)),[-1] if j==self.k-1 else range(6)):
                    h=[x[0]]+([-1] if j==1 else [])+list(x[1])+[x[2]]
                    a.append(sum(w*self.read(f,h[:j]+[p]+h[j+1:]) for p,w in enumerate(z3)))
        if orth:a.append(self.orth)
        if orth and orth!=True:a.extend(self.more(orth))
        v=np.unique(np.asarray(a),axis=0)
        return nub(v) if len(v) else v
    def more(self,mode):
        def drop(p):
            p=list(P[p])
            j=p.index(0)
            p[0],p[j]=p[j],p[0]
            return P.index(tuple(p))
        if 'g' in mode:
            for f in (0,1):
                for i in (I,s12):
                    for j in range(self.m+1):
                        x=[i]+[s12]*j+[I]*(self.m-j)
                        for q in range(6):
                            if P[q][0]!=0:
                                yield 2*self.read(f,x+[q])-self.read(f,x+[drop(q)])
        if 's' in mode:
            for j in range(self.m):
                for q in (I,s01):
                    yield self.read(0,[s01]+[s01]*j+[I]*(self.m-j)+[q])-self.read(0,[I]+[s01]*(j+1)+[I]*(self.m-1-j)+[q])
        if 'o' in mode:
            l=[P.index(mul(P[s02],p)) for p in P]
            r=[P.index(mul(p,P[s01])) for p in P]
            for j in range(self.m+1):
                for q in (I,s12):
                    u=[s12]*j+[I]*(self.m-j)+[q]
                    for p in range(6):
                        x=[p]+u
                        yield self.read(0,list(map(l.__getitem__,x)))-self.read(1,list(map(r.__getitem__,x)))+(1+int(P[p][0]==0))*self.read(1,list(map(r.__getitem__,[drop(p)]+u)))
    def mixed_eig(self):
        for r in product(range(2),repeat=self.k):
            e=self.read(1,[s12*x for x in r])
            d=0
            for t in product(range(2),repeat=self.k):
                a=(-1)**t[-1]
                u=[mul(P[s02*x],P[s12*y]) for x,y in zip(r,t)]
                if t[0]==0:
                    p=[P.index(mul(x,P[s01])) for x in u]
                    d=d+2*a*self.read(1,p)
                p=[P.index(mul(P[s12],mul(x,P[s02]))) for x in u]
                d=d-a*(-1)**t[0]*self.read(0,p)
            yield d,e
    def eig(self,ppt=False):
        if ppt:cs=list(self.mixed_eig())
        # Real variations of G by testing G'=<F| R |FG>.
        # R positive, product of (I +/- swap), omitting denominators.
        for i,n,q in product(range(2),range(self.m+1),range(2)):
            pattern=[i]+[1]*n+[0]*(self.m-n)+[q]
            d=0;e=0
            f=0;g=0
            for j,r in enumerate(product(range(2),repeat=self.k)):
                if ppt:
                    c=prod((y if x else 2-3*y) for x,y in zip(pattern,r))
                    if not c:continue
                    f=f+c*cs[j][0];g=g+c*cs[j][1]
                else:c=(-1)**sum(x*y for x,y in zip(pattern,r))
                e=e+c*self.read(0,[s02*x for x in r])
                for t in product(range(2),repeat=self.k):
                    p=[P.index(mul(P[s12*y],P[s02*x])) for x,y in zip(r,t)]
                    a=c*(-1)**t[-1]
                    if t[0]==0:d=d+2*a*self.read(0,p)
                    d=d-a*(-1)**t[0]*self.read(1,p)
            if ppt:
                yield d+f,e+g
                yield d-f,e-g
            else:yield d,e
    def keys(self):
        for pt in (0,1):
            for l,p,q in product(range(2),combinations_with_replacement(range(2),self.m),range(2)):
                yield pt,(l,)+p+(q,)
    def local_chart(self,f,t,key):
        L=[local(2,int(t!=0),reord(t),i) for i in key]
        assert prod(int(abs(x).max()) for x in L)*self.M<2**62
        n=prod(x.shape[0] for x in L)
        K=kron(L).reshape(n*n,self.M)
        if f not in self.orbs:
            u=self.ids[f].ravel()
            g=np.argsort(u)
            s,a=np.unique(u[g],return_index=True)
            self.orbs[f]=(g,s,a)
        g,s,a=self.orbs[f]
        M=np.zeros((n*n,self.N),np.int64)
        M[:,s]=np.add.reduceat(K[:,g],a,axis=1)
        return M.reshape(n,n,self.N)
    def block(self,pt,key):
        if not pt:V=self.local_chart(0,0,key)
        else:
            A=self.local_chart(0,1,key)
            B=self.local_chart(1,1,key)
            C=self.local_chart(0,2,key)
            V=np.concatenate([np.concatenate((A,B),axis=1),np.concatenate((B.transpose(1,0,2),C),axis=1)],axis=0)
        assert np.array_equal(V,V.transpose(1,0,2))
        return V//gcdrow(V) if np.any(V) else V
    def direct(self,F,G):
        # F,G have dimensions 2 x 2**m x 2, including row i and Q.
        F=F.ravel();G=G.ravel()
        A=kron((F,F,G)).reshape([2]*(3*self.k))
        B=kron((F,F,F)).reshape(A.shape)
        C=kron((F,G,G)).reshape(A.shape)
        ans=[]
        for f,x in self.rep:
            a=[]
            for u in set(permutations(x[1:-1])):
                y=np.array([P[j] for j in x[:1]+u+x[-1:]]).T*self.k+np.arange(self.k)
                Y=(B if f else A).transpose(y.ravel())
                a.append(np.vdot(C if f else A,Y).real)
            ans.append(np.mean(a))
        return np.array(ans)
def test(m):
    t=perf_counter()
    D=RowMom(m,False)
    print('mom',m,D.N,D.R.shape,'elapsed',perf_counter()-t,flush=True)
    from check_row_gap import area
    from check_adaptive import z
    F=z(2,2**m,2);G=z(*F.shape)
    F/=np.linalg.norm(F);G/=np.linalg.norm(G)
    v=D.direct(F,G)
    V=F.reshape(2,-1);U=G.reshape(2,-1)
    J=U@V.conj().T
    def det(x,y):
        t=np.outer(x[:,0],y[:,1])-np.outer(x[:,1],y[:,0])
        h=t.reshape((2,)*(2*m))
        for i in range(m):h=.5*(h+h.swapaxes(i,i+m))
        return h
    def sql(x):return np.vdot(x,x).real
    e=sum(sql(det(x,y)) for x in F for y in G)-2*np.vdot(det(*F),det(*G)).real
    lhs=[D.normal@v,D.gram@v,D.det@v,D.energy@v/2**(m+1),D.w@v/2**(m+2)]
    rhs=[1.,sql(J),2*np.linalg.det(J).real,e,area(F.reshape(-1,2),m+1,0)]
    print('target',lhs,'actual',rhs,flush=True)
    assert np.max(np.abs(D.eq@v))<1.e-10 and np.max(abs(np.array(lhs)-rhs))<1.e-10
    for h in D.keys():
        W=D.block(*h)
        X=W@v
        assert np.linalg.eigvalsh(X).min()>-1.e-8*max(1.,np.linalg.norm(X))
    print('ok',perf_counter()-t,flush=True)
if __name__=='__main__':
    for m in range(1,4):test(m)
