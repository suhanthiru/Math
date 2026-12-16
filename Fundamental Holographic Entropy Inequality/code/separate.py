"""Find concrete graphs violating a candidate by LP separation on a small
set of trial bulk words. No negative result depends on the LP solver.
"""
from frac import *
from labels import costs
from rank import flowcut
from functools import reduce

def domain_edges(X):
    lookup={x:i for i,x in enumerate(X)}
    parent=[]
    for i,x in enumerate(X):
        for r,d in enumerate(x):
            if d:
                j=lookup.get(x[:r]+(0,)+x[r+1:])
                if j is not None:parent.append((i,j,d))
    return parent

def extract(n,E,weights,v,verbose=True):
    # Convert nonnegative approximate multipliers to a small integral graph.
    # Even a poor approximation is usable if the exact dot product is negative.
    m=int((weights>1e-8).sum())
    if not m:return
    def attempt(wts):
        remap={i:i for i in range(n+1)}
        relabel=lambda i:remap.setdefault(i,len(remap))
        edges=[]
        for (i,j),w in zip(E,wts):
            if w>0:edges.append([relabel(i),relabel(j),int(w)])
        if not edges:return
        g=dict(vertices=len(remap),edges=edges)
        e=flowcut(g,n)
        gap=sum(x*y for x,y in zip(v,e))
        if verbose:print('graph',len(edges),len(remap),'max',max(wts),'gap',gap,flush=True)
        if gap<0:return g,e
    a=weights/max(weights)
    for limit in (512,5000):
        F=[Fraction(float(w)).limit_denominator(limit) for w in a]
        k=math.lcm(*(z.denominator for z in F))
        if k<1e7:
            z=attempt([int(f*k) for f in F])
            if z:return z
    for k in [100,10000,1000000]:
        z=attempt(np.rint(a*k).astype(int).tolist())
        if z:return z
    return
def separate(v,X,method='highs-ipm',allpairs=False,limit=60,verbose=True,es=None):
    t=time.monotonic();n,L,R=terms(v)
    A=pins(n,L);B=pins(n,R)
    u=set(A)
    X=list(dict.fromkeys(x for x in X if x not in u))
    r=len(R);m=len(X)
    assert len(set(X))==m
    fixed=np.array(B,dtype=np.int32)
    sgn=1-2*(fixed>0).astype(np.int32)
    D=costs(n,L,X)-fixed.sum(1)
    J=[];I=[];Z=[];b=[]
    E=[];ref=[]
    for i in range(m):
        for p in range(n+1):
            ref.append(len(b))
            E.append((i+n+1,p))
            I.extend([len(b)]*(r+1))
            J.extend(range(i*r,i*r+r));J.append(m*r)
            Z.extend(sgn[p].tolist());Z.append(-1)
            b.append(D[i,p])
    k=m*r+1
    if es is None:es=domain_edges(X) if not allpairs else [(i,j,dist(x,X[j])) for i,x in enumerate(X) for j in range(i)]
    for i,j,d in es:
        ref.append(len(b));E.append((i+n+1,j+n+1))
        I.extend([len(b)]*(r+1));J.extend(range(k,k+r));J.append(m*r)
        Z.extend([1]*r+[-1]);b.append(d)
        for h in range(r):
            for f in (1,-1):
                I.extend([len(b)]*3);J.extend([i*r+h,j*r+h,k+h]);Z.extend([f,-f,-1]);b.append(0)
        k+=r
    C=coo_matrix((Z,(I,J)),shape=(len(b),k)).tocsr()
    c=np.zeros(k);c[m*r]=1
    bounds=[(0,t) for _,t in R]*m+[(0,None)]*(k-m*r)
    if verbose:print('LP',m,len(E),k,len(b),'setup',round(time.monotonic()-t,2),flush=True)
    o=linprog(c,A_ub=C,b_ub=b,bounds=bounds,method=method,options={'threads':1,'time_limit':limit})
    if verbose:print('status',o.status,'opt',o.fun,'sec',round(time.monotonic()-t,3),flush=True)
    if o.success and o.fun>1e-7:
        w=-o.ineqlin.marginals[ref]
        if verbose:print('positive',(w>1e-8).sum(),flush=True)
        return extract(n,E,w,v,verbose)
    return True if o.success else None

if __name__=='__main__':
    tag=sys.argv[1]
    obj=json.load(open(f'tmp/core_{tag}_real_par.json'))
    v=obj['vector']
    k=int(sys.argv[2])
    X=[tuple(c//k for c in x) for x in obj['core']]
    result=separate(v,X,limit=180)
    if isinstance(result,tuple):
        g,e=result
        Path(f'tmp/{tag}_negative.json').write_text(json.dumps(dict(vector=v,graph=g,entropy=e)))
