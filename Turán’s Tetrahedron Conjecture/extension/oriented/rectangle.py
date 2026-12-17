"""Small (3,3) programs for the directed-square problem. Discovery only.
Rectangles: choose two A and two B. Cherry=three slots including the middle
center, mask bit 1 means absent triple on that cherry. If a cross edge
orientation is used, all cherries going out must be absent, all coming in
may be present, the others can be marked to meet all directed squares.
"""
from pathlib import Path
import sys,os,time
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'.deps'))
import numpy as np
from scipy import sparse
from itertools import combinations,permutations,product
from functools import cache
from collections import Counter,defaultdict
import clarabel as cl
start=time.monotonic()
def log(*args): print("%7.2f"%(time.monotonic()-start),*args,flush=True)
R=(0,1,2);C=(3,4,5)
perms=tuple(p+q for r,c in [(R,C),(C,R)] for p in permutations(r) for q in permutations(c))
tri=list(t for t in combinations(range(6),3) if t not in (R,C))
arcs=list(product(R,C))
edges={frozenset(t):1<<i for i,t in enumerate(tri+arcs)}
def c(i,j,k):return edges[frozenset([i,j,k])]
def a(i,j):return edges[frozenset([i,j])]
boxes=[sum(edges[frozenset(e)] for e in combinations(p+q,3)) for p in combinations(R,2) for q in combinations(C,2)]
def hosts(ori):
    if not ori:
        mask=np.arange(1<<18,dtype=np.int32)
        for z in boxes:mask=mask[mask&z!=0]
        return mask
    keep=[]
    for v in range(512):
        h=v<<18
        def tail(i,j):return bool(h&a(i,j))==(i<3)
        vary=0
        for t in tri:
            i,j,k=t if t[1]>=3 else t[::-1]
            x=int(tail(i,j))+int(tail(i,k))
            if x==2:h|=c(i,j,k)
            if x==1:vary|=c(i,j,k)
        # Mode 2 allows all marked paths, including those needed only for
        # larger squares outside this sample. Mode 1 is diagnostic only.
        if ori==2:
            w=vary
            while True:
                if all((w|h)&z for z in boxes):keep.append(w|h)
                if not w:break
                w=(w-1)&vary
            continue
        # omit only paths on a directed square and require a minimal choice
        squares=[z for z in boxes if not h&z]
        need=0
        for z in squares:need|=z
        assert need&~vary==0
        def rec(t,r=0,forced=0):
            while r<len(squares) and squares[r]&t:r+=1
            if r==len(squares):
                used=0
                for z in squares:
                    q=z&t
                    if q and not q&(q-1):used|=q
                if t==used:keep.append(t|h)
                return
            free=squares[r]&~forced
            while free:
                b=free&-free
                rec(t|b,r+1,forced);forced|=b;free-=b
        rec(0)
    return np.array(sorted(keep),dtype=np.int32)
@cache
def induced(S,ori):
    parts=[e for e in tri+(arcs if ori else []) if set(e)<=set(S)]
    return sum(edges[frozenset(e)] for e in parts)
def trans(h,p,ori):
    r=np.zeros_like(h)
    for i,e in enumerate(tri+(arcs if ori else [])):
        s=[p[z] for z in e]
        b=edges[frozenset(s)]
        r|=(((h&b)!=0)^(len(e)==2 and s[0]>=3)).astype(np.int32)<<i
    return r
def census(ori):
    h=hosts(ori);v=h
    log('labelled',len(h))
    for p in perms:
        k=trans(v,p,ori)
        v=v[v<=k]
    orbit=np.column_stack([trans(v,p,ori) for p in perms])
    assert np.array_equal(np.unique(orbit),h)
    log('orbits',len(v))
    return v,orbit
def data(ori,deg):
    v,H=census(ori)
    n=len(v)
    obj=np.array([int(z&((1<<18)-1)).bit_count()/9 for z in v])
    # H_0 critical transitive hosts
    if ori:
        perfect=np.flatnonzero([all(z&r for r in boxes) and all((int(z&r).bit_count()<3) for r in boxes) for z in v])
    H=H.ravel()
    host=np.arange(len(H))//len(perms)
    N=len(H);a0=1/len(perms)
    def M(i,j,k):return (H&c(i,j,k)!=0).astype(float)
    def hist(t,w):
        vals,idx=np.unique(t,return_inverse=True)
        return sparse.coo_matrix((w*a0,(idx,host)),shape=(len(vals),n)).tocsc()
    eq=[];non=[]
    if deg:
        # Each side can add a new source, so each cost is <=1 at an optimum.
        X=1-2*M(0,2,4)-M(0,4,5)
        Z=1-2*M(1,2,4)-M(1,4,5)
        t=H&induced((0,1,3),ori)
        non.append(hist(t,X))
        eq.append(hist(t,X-Z))
    ps=[]
    if deg>=2 and ori:
        def D(i,j):
            if i==j:
                k=5 if i<3 else 2
                return ((H&a(i,k)!=0)^(i<3)).astype(float)
            if i<3 and j<3:return M(i,j,5)
            if i>=3 and j>=3:return M(i,j,2)
            return M(i,j,2)+M(i,j,5)
        def diff(u,v):
            return sum(x*y*D(i,j) for i,x in u.items() for j,y in v.items())
        def group(r,U,shift=0.0):
            pat=H&induced(r,ori)
            keys,li=np.unique(pat,return_inverse=True)
            dim=len(U)
            rows=[]
            for j,v0 in enumerate(U):
                for i,u0 in enumerate(U[:j+1]):
                    val=diff(u0,v0)-shift*sum(u0.values())*sum(v0.values())/4
                    rows.append(sparse.coo_matrix((a0*(val if i==j else 2.**.5*val),(li,host)),shape=(len(keys),n)).tocsc())
            if dim==1:non.append(rows[0])
            else:
                joined=sparse.vstack(rows,format="csr")
                for k in range(len(keys)):ps.append((dim,joined[k::len(keys)].tocsc()))
        group((0,1,2,3,4),[{0:1,1:-1},{0:1,2:-1}])
        if deg>=3:
            group((0,1,3,4),[{0:1,1:-1},{3:1,4:-1},{0:1,3:1}],deg*.001)
        else:group((0,1,3,4),[{0:1,1:-1},{3:1,4:-1}])
    for root,x,y in [((0,3),(1,4),(2,5)),((0,1,2,3),(4,),(5,)),((0,1,3),(4,),(5,))]:
        if not ori and len(root)==3: continue
        t=H&induced(root,ori)
        # order unused labels by permuting the chosen two blocks
        swap=list(range(6))
        for i,j in zip(x,y):swap[i]=j;swap[j]=i
        l=H&induced(root+x,ori)
        r=trans(H,swap,ori)&induced(root+x,ori)
        for key in np.unique(t):
            take=np.flatnonzero(t==key)
            labels,L=np.unique(l[take],return_inverse=True)
            j,Ri=np.unique(r[take],return_inverse=True)
            assert np.array_equal(labels,j)
            dim=len(labels)
            if dim<2:continue
            i=np.minimum(L,Ri);j=np.maximum(L,Ri)
            ind=i+j*(j+1)//2
            val=a0*np.where(i==j,1.,1/np.sqrt(2.))
            mat=sparse.coo_matrix((val,(ind,host[take])),shape=(dim*(dim+1)//2,n)).tocsc()
            ps.append((dim,mat))
    log('eq',sum(m.shape[0] for m in eq),'non',sum(m.shape[0] for m in non),'psd',len(ps),Counter(d for d,m in ps))
    return obj,eq,non,ps,v
def solver(ori,deg):
    p,eq,non,ps,v=data(ori,deg)
    n=len(p)
    q=sparse.vstack([sparse.csc_matrix(np.ones((1,n))),*eq],format='csc')
    # Extract independent sparse equations.
    if q.shape[0]>1:
        from scipy.linalg import qr
        _,r,k=qr(q.T.toarray(),pivoting=True,mode='economic')
        dim=(abs(np.diag(r))>1e-9).sum()
        k=k[:dim]
        assert 0 in k
        q=q[k]
        y=(k==0).astype(float)
    else:y=np.array([1.])
    z=sparse.vstack([sparse.eye(n),*non],format='csc')
    L=[cl.ZeroConeT(q.shape[0]),cl.NonnegativeConeT(z.shape[0]),*[cl.PSDTriangleConeT(d) for d,m in ps]]
    A=sparse.vstack([q,-z,*[-m for d,m in ps]],format='csc')
    b=np.zeros(A.shape[0]);b[:len(y)]=y
    settings=cl.DefaultSettings();settings.verbose=False;settings.max_threads=1;settings.max_iter=80
    log('system',A.shape,A.nnz)
    res=cl.DefaultSolver(sparse.csc_matrix((n,n)),p,A,b,L,settings).solve()
    log('answer',ori,deg,res.status,res.obj_val,res.obj_val_dual)
    h=np.array(res.x)
    log('active',sum(h>1.e-8),[(int(v[g]),round(h[g],6)) for g in np.argsort(-h)[:12]])
    np.savez('rectangle%d-%d.npz'%(ori,deg),v=v,x=h,y=res.z,s=res.s)
if __name__=='__main__':solver(int(sys.argv[1]),int(sys.argv[2]))
