"""Look for short superbalanced candidate lifts using projected graph tests.
Search only. The mixed integer relaxation is a necessary test.
"""
from liftlp import *
from scipy.sparse import csr_matrix, hstack as hcat
from labels import size
import itertools as it
def data(cap=2):
    v,L,R,a,s,u,w,p,B=equalities()
    W,S=starset(8,cap,14)
    D=(S[:,w]-S[:,u])*s.astype(np.int16)
    b=-(S@a)
    print('n',len(D),'tight',int((b==0).sum()),flush=True)
    nc=len(s)
    ones=np.eye(nc,dtype=int)
    star=np.array([10,11,12,13])
    r=[i+len(L) for i,(m,z) in enumerate(R) if m&1]
    col=r[3:7][::-1]
    univ=r[-1]
    J=[]
    for k in (1,2,3):
        for T in it.combinations(range(4),k):
            cols=[col[i] for i in range(4) if k==3 or k==2 and i not in T]
            row=ones[univ]-ones[star[list(T)]].sum(0)
            J.append((row+sum((ones[i] for i in cols),0),0))
            if col[0] in cols:J.append((row+sum((ones[i] for i in cols if i!=col[0]),0),-1))
    return v,L,R,D,b,B,J,W

def solve(cap=2,legal=False,total=12):
    v,L,R,D,b,B,J,W=data(cap)
    rng=np.random.default_rng(392)
    mc=len(L)+len(R)
    # z=amount, on=[z>=1], full=[z=a]
    bounds=np.array([a for m,a in L+R],dtype=int)
    I=np.eye(3*mc,dtype=int)
    X=I[:mc];Y=I[mc:2*mc];Z=I[2*mc:]
    C=[LinearConstraint(B@X,0,0),LinearConstraint(np.array([x for x,_ in J])@X,[y for _,y in J],np.inf)]
    for i,t in enumerate(bounds):
        C.append(LinearConstraint(X[i]-Y[i],0,np.inf))
        C.append(LinearConstraint(X[i]-t*Y[i],-np.inf,0))
        C.append(LinearConstraint(X[i]-t*Z[i],0,np.inf))
        C.append(LinearConstraint(X[i]-Z[i],-np.inf,t-1))
        if legal and i<len(L):
            for j,(w,a) in enumerate(L):
                if L[i][0]&w==0:C.append(LinearConstraint(Y[i]+Y[j],-np.inf,1))
                if L[i][0]&w==L[i][0] and i!=j:C.append(LinearConstraint(Y[i]-Z[j],-np.inf,0))
    active=(W.sum(1)<=5)
    out=[]
    cost0=(Y-Z)[:len(L)].sum(0)
    cost1=(Y-Z)[len(L):].sum(0)
    ub=np.r_[bounds,np.ones(2*mc,int)]
    for group in [(11,12,13),(10,11,12),(0,1,2)]:
        lo=np.zeros(len(ub));hi=ub.copy()
        lo[list(group)]=hi[list(group)]=1
        K=[]
        for step in range(total):
            cost=cost0+cost1*.08+rng.normal(size=3*mc)*.006
            for iteration in range(100):
                lhs=hcat([csr_matrix(D[active]),csr_matrix((active.sum(),2*mc))])
                constr=C+K+[LinearConstraint(lhs,b[active],np.inf)]
                opt=milp(cost,integrality=1,bounds=Bounds(lo,hi),constraints=constr,options=dict(time_limit=25))
                if opt.x is None:break
                sol=opt.x.round().astype(np.int16)
                f=sol[:mc]
                gap=D@f-b
                ids=np.flatnonzero(gap<0)
                if len(ids)==0:break
                active[ids[np.argsort(gap[ids])[:50]]]=True
            if opt.x is None:
                print(group,step,'cuts',active.sum(),opt.message,flush=True)
                break
            if gap.min()<0:break
            # exclude this exact pattern of which left terms and copies carry H
            i=sol[mc:mc+len(L)]
            j=sol[2*mc:2*mc+len(L)]
            J0=(1-2*i)@Y[:len(L)]+(1-2*j)@Z[:len(L)]
            K.append(LinearConstraint(J0,1-i.sum()-j.sum(),np.inf))
            x=f[:len(L)].tolist();y=f[len(L):].tolist()
            _,l,r=terms(lv(v,x,y))
            print(group,step,'cuts',active.sum(),len(l),size(l,False),len(r),size(r),''.join(map(str,x)),''.join(map(str,y)),flush=True)
            out.append(f.tolist())
            Path('tmp/sparselift'+str(cap)+str(int(legal))+'.json').write_text(json.dumps(out))
if __name__=='__main__':solve(int(sys.argv[1]),bool(int(sys.argv[2])),int(sys.argv[3]))
