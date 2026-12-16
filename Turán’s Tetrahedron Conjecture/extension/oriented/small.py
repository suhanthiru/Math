"""Five-slot flag program for oriented graphs with optional square covers.
No numerical optimization here is used as proof.
"""
from pathlib import Path
import sys, os, time
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'.deps'))
import numpy as np
from scipy import sparse
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter,defaultdict
start=time.monotonic()
def log(*args):print("%7.2f"%(time.monotonic()-start),*args,flush=True)
def pairs(n):return sorted(combinations(range(n),2),key=lambda t:t[::-1])
def motifs(n):
    return sorted(combinations(range(n),3),key=lambda t:t[::-1])
@cache
def perms(n):return tuple(permutations(range(n)))
def graph(n,num):
    d=[[0]*n for i in range(n)]
    for a,b in pairs(n):
        x=num%3
        d[a][b]=x
        d[b][a]=(-x)%3
        num//=3
    assert num==0
    return d
def code(d,u):
    v=0
    for j in range(len(u)-1,0,-1):
        for i in range(j-1,-1,-1):v=v*3+d[u[i]][u[j]]
    return v
@cache
def reps(n):
    rest=set(range(3**len(pairs(n))))
    ans=[]
    while rest:
        u=next(iter(rest))
        h=graph(n,u)
        g=set(code(h,p) for p in perms(n))
        ans.append(min(g));rest-=g
    return tuple(sorted(ans))
def allowed(d,t):
    return all((d[i][j] or d[i][k]) and (d[i][j]!=1 or d[i][k]!=1) for i,j,k in permutations(t))
def ispath(d,t):return allowed(d,t) and any(d[i][j]==0 for i,j in combinations(t,2)) and any(d[i][j]==d[j][k]==1 for i,j,k in permutations(t))
def flag(d,p,k):
    if k==1:return min(code(d,p),code(d,(p[0],p[2],p[1])))
    return code(d,p)//27
def setup(n=5):
    data={}
    for num in reps(n):
        g=graph(n,num)
        angles=motifs(n)
        edge=sum((1<<b) for b,t in enumerate(angles) if allowed(g,t))
        path=sum((1<<b) for b,t in enumerate(angles) if ispath(g,t))
        sq=[]
        for u in combinations(range(n),4):
            mask=sum(1<<angles.index(t) for t in combinations(u,3))
            if (mask&edge)==mask:
                assert mask&path==mask
                sq.append(mask)
        data[num]=g,edge,path,tuple(sq)
    return data
def variants(edge,path,sq,mode):
    if mode=='free':
        if not sq:yield edge
    elif mode=='all':
        p=path
        while True:
            if all(p&mask for mask in sq):yield edge^p
            if p==0:break
            p=(p-1)&path
    elif mode=='min':
        covers={0}
        for mask in sq:
            choices={v|(mask&(1<<j)) for v in covers for j in range(10) if mask>>j&1}
            covers={v for v in choices if not any(w!=v and w&v==w for w in choices)}
        for p in sorted(covers):yield edge^p
    else:raise ValueError(mode)
def rooted_triplet(d,t):
    i,j,k=t
    return min(code(d,(i,j,k)),code(d,(i,k,j)))
def layout(mode='free'):
    data=setup()
    n=5
    log('orbits',len(data),'induced square free',sum(not q[-1] for q in data.values()))
    hosts=[(j,b) for j,(_,edge,path,sq) in data.items() for b in variants(edge,path,sq,mode)]
    tags=sorted(set(a for a,b in hosts))
    log('marked hosts',len(hosts),'underlying',len(tags))
    idx={a:i for i,a in enumerate(tags)}
    ids=np.array([idx[a] for a,b in hosts])
    letters=motifs(5)
    triid={p:i for i,t in enumerate(letters) for p in permutations(t)}
    marks=[]
    for j,g in data.items():
        d=g[0]
        if j not in idx:continue
        marks.extend(rooted_triplet(d,p[:3]) for p in perms(5))
    markers=sorted(set(marks))
    # degree tests at the first draw, with two independent witnesses.
    at=np.zeros((len(hosts),len(markers)),dtype=np.int64)
    stat=np.zeros_like(at)
    trip=np.zeros((len(tags),27),dtype=np.int64)
    sqmiss=np.zeros(len(tags),dtype=np.int64)
    non=np.zeros(len(tags),dtype=np.int64)
    for num in tags:
        d=data[num][0]
        r=idx[num]
        for p in perms(n):
            trip[r,code(d,p[:3])]+=1
            sqmiss[r]+=int(not(d[p[0]][p[1]] or d[p[2]][p[3]]))
            non[r]+=int(not d[p[0]][p[1]])
    for j,(num,ed) in enumerate(hosts):
        d=data[num][0]
        for p in perms(5):
            u=markers.index(rooted_triplet(d,p[:3]))
            at[j,u]+=1
            stat[j,u]+=9*(ed>>triid[p[0],p[3],p[4]]&1)-5
    assert np.all(at.sum(axis=1)==120)
    assert np.all(stat.sum(axis=1)==np.array([12*(9*b.bit_count()-50) for a,b in hosts]))
    blocks={}
    for k in (1,3):
        size=(5+k)//2
        for root in reps(k):
            values=defaultdict(Counter)
            flags=set()
            for rep in tags:
                g=data[rep][0]
                for p in perms(n):
                    if code(g,p[:k])!=root:continue
                    x=flag(g,p[:size],k)
                    y=flag(g,p[:k]+p[size:],k)
                    values[(x,y)][idx[rep]]+=1; flags.update([x,y])
            if not flags:continue
            labels=sorted(flags);nv=len(labels)
            X=np.zeros((nv,nv,len(tags)),np.int32)
            for (x,y),v in values.items():
                i,j=labels.index(x),labels.index(y)
                for b,l in v.items():X[i,j,b]=l
            assert np.array_equal(X,X.transpose(1,0,2))
            blocks[k,root]=(labels,X)
    return hosts,tags,ids,markers,at,stat,trip,sqmiss,non,blocks

def solve(mode,solver='clarabel',method='p',bound=.557277):
    import clarabel as cb
    info=layout(mode)
    hosts,tags,ids,markers,at,stat,trip,sqmiss,non,blocks=info
    h=len(hosts);m=len(tags)
    log('design',len(markers),[(k,len(f)) for k,(f,V) in blocks.items()])
    # Variables are host probabilities. All constraints encoded as Ax+s=b.
    A=[sparse.csr_matrix(np.ones((1,h)))]
    b=[np.ones(1)];cones=[cb.ZeroConeT(1)]
    c=np.array([e.bit_count()/10 for u,e in hosts])
    missing=non[ids]/120
    if method=='r':target=-missing
    elif method=='p':target=-c
    else:
        target=-missing
        if method.startswith('v'):
            a=float(method[1:])
            target=-missing+a*(sqmiss[ids]/120-(2*missing/3-1/9))
        elif method.startswith('x'):
            u,v,w=map(float,method[1:].split(','))
            # Q = induced missing wedge, V = squared out-mass deviation
            q=np.zeros(len(tags));z=np.zeros_like(q)
            for j,num in enumerate(tags):
                g=graph(5,num)
                q[j]=sum(g[i][k]==0 and g[i][l]==0 and g[k][l]!=0 for i,k,l in permutations(range(5),3))/60
                z[j]=sum(g[i][k]==g[i][l]==1 for i,k,l in permutations(range(5),3))/60
            var=z[ids]-(1-missing)/3+1/9
            target=-(u*(missing-1/3)+v*var+w*q[ids])
        else:raise ValueError(method)
    # Rooted degree bounds at a hypothetical counterexample.
    # Upper limit uses the already certified seven-vertex bound.
    prior=stat/1080
    A.extend([-sparse.eye(h),-sparse.csr_matrix(prior.T),sparse.csr_matrix((prior-(bound-5/9)*at/120).T)])
    b.append(np.zeros(h+2*len(markers)))
    cones.append(cb.NonnegativeConeT(len(b[-1])))
    index=np.zeros(m);index[ids]=1
    lift=sparse.coo_matrix((np.ones(h),(ids,np.arange(h))),shape=(m,h)).tocsr()
    scales={}
    for k,(f,V) in blocks.items():
        raw=len(f)
        j,i=np.tril_indices(raw)
        u=sparse.csr_matrix(V[j,i,:]*np.where(i==j,1,np.sqrt(2))[:,None])
        scales[k]=10.
        A.append(-(u@lift)/scales[k])
        b.append(np.zeros(len(i)))
        cones.append(cb.PSDTriangleConeT(raw))
    A=sparse.vstack(A,format='csc');b=np.concatenate(b)
    log('program',A.shape,A.nnz)
    settings=cb.DefaultSettings()
    settings.verbose=True
    settings.max_iter=130
    settings.max_threads=2
    settings.tol_gap_abs=settings.tol_gap_rel=settings.tol_feas=1e-9
    p=cb.DefaultSolver(sparse.csc_matrix((h,h)),target,A,b,cones,settings)
    sol=p.solve()
    y=np.array(sol.x)
    log('status',sol.status,'obj',sol.obj_val,'dual',sol.obj_val_dual,'density',c@y,'missing',missing@y,'gap',(missing@y)-1/3,'variance',sqmiss[ids]@y/120-(missing@y)**2)
    if method.startswith('x'):log('moments','V',var@y,'Q',q[ids]@y)
    file='small-'+mode+'-'+method+'.npz'
    np.savez(file,x=y,z=sol.z,hosts=hosts,coef=target,at=at,stat=stat)
    log('saved',file)
if __name__=='__main__':solve(sys.argv[1],method=sys.argv[2])
