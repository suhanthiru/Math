"""Explore 1-terminal fibre over F7. Any yielded candidate needs certification."""
from liftlp import *
from treecuts import addtree
from sparselift import data
from scipy.sparse import csr_matrix
from labels import size
from closure import closure
from functools import lru_cache

def symmetry():
    # permutation group fixing A,O and H, permuting ordered pairs BC,DE,FG
    look={m:i for i,m in enumerate(masks(8))}
    for p in it.permutations(range(3)):
        t=[0]+[1+2*i+d for i in p for d in range(2)]+[7]
        yield np.array([look[sum(1<<u for i,u in enumerate(t) if m>>i&1)] for m in masks(8)])
def populate():
    v,L,R,a,s,u,w,p,B=equalities()
    v,L,R,D,b,B,J,W=data(2)
    S=np.load('tmp/basic.npy')
    D=np.vstack([D,(S[:,w]-S[:,u])*s])
    b=np.r_[b,-(S@a)]
    return v,L,R,a,s,u,w,B,J,W,D,b
def solve(seq=0,group=0,rounds=100):
    t=time.monotonic()
    v,L,R,a,s,u,w,B,J,W,D,b=populate()
    mc=len(L)+len(R)
    bounds=np.array([a for m,a in L+R],dtype=int)
    rng=np.random.default_rng(seq)
    C=[LinearConstraint(B,0,0),LinearConstraint(np.array([x for x,_ in J]),[y for _,y in J],np.inf)]
    active=list(np.flatnonzero(W.sum(1)<=5))
    lo=np.zeros(len(bounds));hi=bounds.copy()
    T=[(11,12,13),(10,11,12),(0,1,2)][group]
    lo[list(T)]=hi[list(T)]=1
    A=Path('tmp/treecuts%d.npy'%group)
    initial=[]
    if A.exists():initial.extend(np.load(A))
    else:
        for p in ('tmp/sparselift21.json','tmp/liftlp2.json','tmp/sparselift20.json'):
            if not Path(p).exists():continue
            for c in json.load(open(p)):
                mat=addtree(lv(v,c[:20],c[20:]),1800,15)
                if mat is not None:initial.extend(mat[:4])
    old=set();rows=[];sym=list(symmetry())
    def addcuts(mat):
        for e in mat:
            for T in sym:
                z=e[T].astype(np.int16)
                h=((z[w]-z[u])*s).astype(np.int16)
                c=(h.tobytes(),int(z@a))
                if c in old:continue
                old.add(c);rows.append(z)
    addcuts(initial)
    print('group',group,'initial',len(rows),'sec',time.monotonic()-t,flush=True)
    cost=np.zeros(mc)
    for step in range(rounds):
        S=np.array(rows,dtype=np.int16)
        d=np.vstack([D,(S[:,w]-S[:,u])*s]).astype(np.int16)
        z=np.r_[b,-(S@a)].astype(np.int16)
        for iteration in range(150):
            constr=C+[LinearConstraint(csr_matrix(d[active]),z[active],np.inf)]
            opt=milp(cost,integrality=1,bounds=Bounds(lo,hi),constraints=constr,
                     options=dict(time_limit=15,disp=False))
            if opt.x is None:break
            X=opt.x.round().astype(np.int16)
            gap=d@X-z
            ids=np.flatnonzero(gap<0)
            if len(ids)==0:break
            # activate violated cuts, prioritizing egregious ones
            active.extend(ids[np.argsort(gap[ids])[:18]].tolist())
        if opt.x is None:
            print(group,step,'cuts',len(active),opt.message,'sec',time.monotonic()-t,flush=True)
            break
        if gap.min()<0:break
        x=X[:len(L)].tolist();y=X[len(L):].tolist()
        q=lv(v,x,y); _,l,r=terms(q)
        print(group,step,'cuts',len(active),len(rows),'size',size(l,False),size(r),''.join(map(str,x)),''.join(map(str,y)),'sec',round(time.monotonic()-t,2),flush=True)
        extra=addtree(q,5000,75)
        if extra is None:
            print('survivor',closure(q,5000)[0],flush=True)
            with open(f'tmp/lives{group}.jsonl','a') as fout:fout.write(json.dumps(X.tolist())+'\n')
            cost=rng.normal(size=mc)
        else:
            nold=len(rows)
            addcuts(extra)
            assert len(rows)>nold
            active.extend(range(len(D)+nold,len(D)+min(nold+6,len(rows))))
            np.save(A,np.array(rows,dtype=np.int16))
        if time.monotonic()-t>420:break
if __name__=='__main__':
    for g in sys.argv[1:]:solve(group=int(g))
