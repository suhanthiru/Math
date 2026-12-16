"""Probe the sign-coherent fibre over F7 using necessary star inequalities."""
from stars import *
from scipy.optimize import milp,LinearConstraint,Bounds
from lift import lv,fmt

def equalities():
    v=hipvec('F7')
    _,L,R=terms(v)
    # shifts of the old entropy coordinates from I to IH
    n=8
    support=np.array([m for m,a in L+R])
    sg=np.array([1]*len(L)+[-1]*len(R))
    full=masks(8)
    u=np.array([full.index(m) for m in support])
    w=np.array([full.index(m+128) for m in support])
    a=np.zeros(255,np.int16)
    a[u]=[q*s for (_,q),s in zip(L+R,sg)]
    Mtr=np.stack([np.ones(len(u),np.int32)]+[(support>>i)&1 for i in range(7)])*sg
    return v,L,R,a,sg,u,w,support,Mtr
def go(cap,total):
    v,L,R,a,s,u,w,p,B=equalities()
    W,S=starset(8,cap,total)
    # include tight rank witnesses with H an extra leaf attached to an old party
    D=(S[:,w]-S[:,u])*s.astype(np.int16)
    b=-(S@a)
    print('n',len(D),'tight',int((b==0).sum()),flush=True)
    nc=len(s)
    ones=np.eye(nc,dtype=int)
    star=np.array([10,11,12,13])
    r=[i+len(L) for i,(m,z) in enumerate(R) if m&1]
    col=r[3:7][::-1]
    univ=r[-1]
    # pair/triple constraints
    J=[]
    for k in (1,2,3):
        for T in it.combinations(range(4),k):
            cols=[col[i] for i in range(4) if k==3 or k==2 and i not in T]
            row=ones[univ]-ones[star[list(T)]].sum(0)
            J.append((row+sum((ones[i] for i in cols),0),0))
            if col[0] in cols:J.append((row+sum((ones[i] for i in cols if i!=col[0]),0),-1))
    C=[LinearConstraint(B,0,0),LinearConstraint(*[np.array(z) for z in zip(*J)],np.inf)]
    rng=np.random.default_rng(67)
    hi=np.array([b for _,b in L+R])
    lo=np.zeros(nc)
    # active set of cuts
    active=(W.sum(1)<=5)
    out=[]
    for group in [(11,12,13),(10,11,12),(0,1,2)]:
        d=lo.copy();t=hi.copy()
        d[list(group)]=t[list(group)]=1
        for step in range(6):
            cost=rng.normal(size=nc)
            for iteration in range(125):
                constr=C+[LinearConstraint(D[active],b[active],np.inf)]
                opt=milp(cost,integrality=1,bounds=Bounds(d,t),constraints=constr,
                         options=dict(time_limit=55,disp=False))
                if not opt.success:break
                X=opt.x.round().astype(np.int16)
                gap=D@X-b
                ids=np.flatnonzero(gap<0)
                if len(ids)==0:break
                active[ids[np.argsort(gap[ids])[:40]]]=True
            print(group,step,'cuts',active.sum(),opt.status,round(opt.fun,1) if opt.success else opt.message,flush=True)
            if not opt.success:break
            print('g',gap.min(),''.join(map(str,X[:len(L)])),''.join(map(str,X[len(L):])),flush=True)
            if gap.min()>=0:out.append(X.tolist())
    Path(f'tmp/liftlp{cap}.json').write_text(json.dumps(out))
if __name__=='__main__':go(*map(int,sys.argv[1:3]))
