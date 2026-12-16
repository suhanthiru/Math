"""Search graph-inequality space around an obstructed tetrahedral interval.
The LP, symmetry and truncated graph library are only search heuristics.
"""
from fastmed import fast
from peel import *
from treecuts import witness
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
from scipy.sparse import csr_matrix
from fractions import Fraction
import warnings
warnings.filterwarnings("ignore",message='Unrecognized options')

def subgroup(name):
    table=dict(zip(it.permutations(range(4)),orbits(7)))
    ident=(0,1,2,3)
    if name=='S4':yield from table.values();return
    if name=='S3':
        for p,perm in table.items():
            if not p[0]:yield perm
        return
    gens={'V4':[(1,0,3,2),(2,3,0,1)],'Vb':[(1,0,2,3),(0,1,3,2)],
          'D8':[(1,0,2,3),(2,3,0,1)],'C4':[(1,2,3,0)],'C3':[(0,2,3,1)],
          'C2':[(1,0,2,3)],'C22':[(1,0,3,2)],'I':[]}
    H={ident}
    while 1:
        G=H|{tuple(p[i] for i in s) for s in H for p in gens[name]}
        if len(G)==len(H):break
        H=G
    for p in sorted(H):yield table[p]

def shape(m):
    if not m&1:return 'other'
    a=m//2
    stars=[(1<<0)+(1<<2)+(1<<4),(1<<0)+(1<<3)+(1<<5),(1<<1)+(1<<2)+(1<<5),(1<<1)+(1<<3)+(1<<4)]
    if a==63:return 'U'
    if a in stars:return 'star'
    if (a^63) in stars:return 'tri'
    if any((a&s)==s for s in stars):return 'off'
    if not a:return 'A'
    if a.bit_count()==1:return 'single'
    if a.bit_count()==2:return 'match' if a in (3,12,48) else 'adj'
    return 'pos'
def mksys(sym='S3',style='basic',k=1):
    m=masks(7)
    V=np.array([shape(x) for x in m])
    q0=centered(hipvec('E0'))
    group=list(subgroup(sym))
    classes=sorted({tuple(sorted({int(g[i]) for g in group})) for i in range(len(m))})
    rows=[];bounds=[];fixed=np.zeros(len(m),dtype=np.int16)
    for C in classes:
        typ=V[C[0]]
        assert all(V[j]==typ for j in C)
        if typ in ('U','star') or (typ!='other' and style=='fixed') or (typ=='match' and style=='basic'):
            fixed[list(C)]=q0[C[0]]*k
            continue
        if typ=='off' or typ in ('adj','pos') and style not in ('rich','adj') or typ=='pos' and style=='adj':continue
        z=np.zeros(len(m),np.int16);z[list(C)]=1
        for s in (1,-1):
            if s==1 and typ=='tri':continue
            if s==-1 and typ=='pos':continue
            rows.append(s*z)
    rows=np.stack(rows)
    flags=M(7)
    E=compact(np.stack([flags[:,i]^flags[:,j] for i,j in it.combinations(range(8),2)])@rows.T)
    B=np.stack([flags[:,i]^flags[:,j] for i,j in it.combinations(range(8),2)])
    return fixed,rows,B@rows.T,-(B@fixed)
def score(v):
    # Main screening metric: rank of forced graph trees.
    from signals import bitvec,bitrows,median
    rc,R=fast(v,cap=8000)
    if rc is not True:return rc,None
    n=len(v).bit_length();size0,P,T=R
    F=[];rows=set()
    for i,(x,y) in enumerate(P):
        F.append(bitvec(M(n)[:,i]) if T[i] is None else median(*(F[h] for h in T[i])))
        for j in range(i):
            a,b=P[j]
            if (x^a).bit_count()==(y^b).bit_count():rows.add(F[i]^F[j])
        if len(rows)>10000:
            z=list(rows); rows={z[k] for k in pick(bitrows(z,len(v)))}
    Z=bitrows(list(rows),len(v))
    _,L,R=terms(v)
    return True,[size0,len(L),size(L,False),size(R),int(rank(Z)),int(len(L)+len(R)-rank(Z[:,np.flatnonzero(v)]))]
def normalize(q):
    t=[Fraction(float(y)).limit_denominator(500) for y in q]
    l=math.lcm(*(z.denominator for z in t))
    if l>2000:return
    a=[int(z*l) for z in t]
    g=math.gcd(*a)
    return [x//g for x in a]
def library():
    W,T=starset(7,3,16)
    small=(W.sum(1)<=6)&(W.max(1)<=2)
    tight=np.array(json.load(open('records/F7_entropy_1.json')),np.int16)
    prev=[]
    for f in Path('tmp').glob('tf_*.npy'):
        z=np.load(f)
        if len(z):prev.extend(z)
    return T[small],np.vstack([T[~small],tight]+([np.stack(prev)] if prev else []))

class Explore:
    def __init__(self,tag,lib=None):
        self.file=Path(f'tmp/tf_{tag}.jsonl')
        self.neg=Path(f'tmp/tf_{tag}.npy')
        self.init,self.tests=library() if lib is None else lib
        self.sym=list(orbits(7))
        self.extra=[];self.past=set();self.seen=set()
        self.t=time.monotonic()
        if self.file.exists():
            for s in self.file.read_text().splitlines():self.seen.add(tuple(json.loads(s)['q']))
    def explore(self,sym,style,steps,integer=0,seed=0,k=1):
        fix,Q,A,b=mksys(sym,style,k);W=len(Q)
        rng=np.random.default_rng(seed)
        print('begin',sym,style,k,steps,'variables',W,'sec',time.monotonic()-self.t,flush=True)
        G=self.init.astype(np.int32)
        base=G@Q.T;rhs=-G@fix
        B=self.tests.astype(np.int32)
        prods=B@Q.T;off=-(B@fix)
        active=np.zeros(len(B),bool)
        tests=0;L=[];d=[];pos=0
        h=abs(Q).sum(1)
        origin=h.copy()
        for turn in range(steps):
            # Direction interior to positive combinations of sparse graph tests
            r=rng.random(W)
            st=turn%6
            m=0 if st==0 else 2**rng.integers(1,6)
            z=np.zeros(127)
            if m:
                i=rng.choice(len(B),size=m)
                z=(B[i].T@rng.random(m))/m
                z=z/(z.max()+1e-6)
            cost=Q@z*(1+10*rng.random())+h*(0.07+r**(1 if st==0 else 3))
            if turn==0:cost=h.astype(float)
            if st==5:cost=h*(.01+r**5)
            for iteration in range(140):
                if pos<len(self.extra):
                    Y=np.stack(self.extra[pos:]).astype(np.int32);pos=len(self.extra)
                    L.append(Y@Q.T);d.append(-Y@fix)
                C=np.vstack([base,prods[active]]+L)
                D=np.concatenate([rhs,off[active]]+d)
                if integer:
                    result=milp(cost,integrality=1,constraints=[LinearConstraint(A,b,b),LinearConstraint(csr_matrix(C),D,np.inf)],bounds=Bounds(0,6*k),options=dict(threads=1,time_limit=10))
                else:
                    result=linprog(cost,-C,-D,A_eq=A,b_eq=b,options=dict(threads=1,time_limit=8))
                if result.x is None:break
                cur=result.x
                gap=prods@cur-off
                violated=np.flatnonzero(gap<-1e-6)
                if len(violated):
                    active[violated[np.argsort(gap[violated])[:40]]]=1
                    continue
                q=normalize(fix+cur@Q)
                if q is None:break
                tests+=1
                mass=sum(-z for z in q if z<0)
                if mass>64:break
                rc,r=fast(q,7000)
                if rc is False:
                    tr,e=witness(q,(rc,r))
                    for p in self.sym:
                        f=e[p].astype(np.int32)
                        key=f.tobytes()
                        if key in self.past:continue
                        self.past.add(key)
                        self.extra.append(f)
                    if len(self.extra)>len(L)+200 and tests%30==0:np.save(self.neg,np.stack(self.extra))
                    continue
                if rc is None:break
                y=min(tuple(np.asarray(q)[p].tolist()) for p in self.sym)
                if y in self.seen:break
                self.seen.add(y)
                if q[-1]%2==0 and -q[-1]>3:break
                rc,stats=score(q)
                record=dict(sym=sym,style=style,step=turn,k=-q[-1],score=stats,q=q)
                with self.file.open('a') as out:print(json.dumps(record),file=out)
                print('cand',sym,style,turn,'k',-q[-1],stats,'cnt',len(self.seen),'trees',len(self.extra),'sec',round(time.monotonic()-self.t,2),flush=True)
                break
        if self.extra:np.save(self.neg,np.stack(self.extra))
        print('done',tests,int(active.sum()),len(self.extra),len(self.seen),round(time.monotonic()-self.t,2),flush=True)
if __name__=='__main__':
    E=Explore(sys.argv[1])
    for j,s in enumerate(sys.argv[4:]):
        for u,z in enumerate(sys.argv[2].split(',')):
            E.explore(s,z,int(sys.argv[3]),int(sys.argv[1].startswith('int')),seed=907+j*2051+u)
