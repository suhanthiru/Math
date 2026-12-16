"""Turn a failed interval relaxation into a concrete graph. The LP and all
heuristics are followed by an exact entropy/capacity and negativity check."""
from projection import *
from rank import flowcut
from fractions import Fraction

def witness(v,p,q,P=None,limit=20,mode=0):
    if P is None:P=profile(v)
    n,L,R,F,G,T=P
    ll,rr,needs,(U,W)=condition(v,p,q,P)
    o,E,X=solve(ll,rr,needs,limit=limit,farkas=True)
    if not o.success or o.fun<=1e-7:return
    assert len(T)==len(F) and all(t is None for t in T[:n+1])
    Xid={x:j for j,x in enumerate(X)}
    nc=len(needs);k=len(rr)
    weights=-o.ineqlin.marginals
    H=-o.eqlin.marginals.copy()
    J=(G^G[p])>0
    J[:,W]=False
    Z=np.zeros((len(X),len(R)))
    w=collections.defaultdict(float)
    m=len(T)
    for ((x,B),(mass,a)),u in zip(needs.items(),weights[:nc]):
        if u<1e-8:continue
        i=Xid[x]
        w[m+i,a]+=u/2;H[i]-=u/2
        Z[i]+=(u/2)*(2*J[a].astype(float)-1)
    for (i,j),u in zip(E,weights[nc:].reshape(-1,k).max(1)):
        if u<1e-8:continue
        w[m+i,m+j]+=u/2
        H[i]-=u/2
        H[j]+=u/2
    for i,a in enumerate(H):
        s=max(abs(a),Z[i].max() if not mode else 0)
        if s+a>=1e-8:w[m+i,p]+=(s+a)/2
        if s-a>=1e-8:w[m+i,q]+=(s-a)/2
    # Combine all uses of each recursively defined forced point.
    demands=np.zeros(m)
    for (i,j),u in w.items():
        if j<m:demands[j]+=u
    for i in reversed(range(n+1,m)):
        if demands[i]>1e-8:
            for j in T[i]:
                w[i,j]+=demands[i]
                demands[j]+=demands[i]
    def integerize(w):
        W=np.array(list(w.values()))
        W=W/W.max()
        for lim in (200,20000):
            a=[Fraction(t).limit_denominator(lim) for t in W]
            Lcm=math.lcm(*(t.denominator for t in a))
            if Lcm<=10000000:
                yield [int(t*Lcm) for t in a]
                break
        yield np.round(W*100000).astype(int).tolist()
    for sol in integerize(w):
        names={i:i for i in range(n+1)}
        def index(i):return names.setdefault(i,len(names))
        edges=[[index(i),index(j),int(a)] for (i,j),a in zip(w,sol) if a]
        g=dict(vertices=len(names),edges=edges)
        z=flowcut(g,n)
        gap=sum(a*b for a,b in zip(z,v))
        if gap<0:return g,z,gap
    return False

def find(v,P=None,cap=40000,limit=7):
    if P is None:P=profile(v)
    if P is None:return
    n,L,R,F,G,T=P
    tests=[]
    for i in range(n+1):
        for j in range(i):
            cond=condition(v,i,j,P)
            if not cond:continue
            l,r,c,axes=cond
            tests.append((size(l,False)*len(r),i,j,l,r,c))
    count=0
    for cost,p,q,l,r,c in sorted(tests,key=lambda z:z[0]):
        if not 0<cost<=cap:continue
        res,E,x=solve(l,r,c,limit=limit)
        if res is False:
            a=witness(v,p,q,P,limit=limit*3)
            if a:return a
        if res:count+=1
    return None
if __name__=='__main__':
    for path in sorted(Path('tmp').glob('project_reject_*.json')):
        u=json.loads(path.read_text())
        v=u['q'];p=u['p'];q=u['r']
        t=time.monotonic()
        z=witness(v,p,q)
        print(path,p,q,z and (z[0]['vertices'],len(z[0]['edges']),z[2]),'s',round(time.monotonic()-t,2),flush=True)
        if z:
            tag=path.stem[len('project_reject_'):]
            Path(f'tmp/project_{tag}_negative.json').write_text(json.dumps(dict(vector=v,graph=z[0],entropy=z[1])))
