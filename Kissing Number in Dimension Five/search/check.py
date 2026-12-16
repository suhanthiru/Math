"""Independent integer replay and cap test, from project directory.
Coordinates have squared norm 200. A vertex p/b has integer vector p, b>0.
"""
import itertools as it, numpy as np
from math import gcd, isqrt
from fractions import Fraction
from collections import Counter, defaultdict


def seeds():
    D = sorted(set().union(*(set(it.permutations((a,b,0,0,0))) for a,b in it.product((-10,10),repeat=2))))
    L = [x for x in D if x[-1]!=10]+[x+(10,) for x in it.product((-5,5),repeat=4) if x.count(-5)%2]
    def change(a):
        return [tuple(v+8 for v in x) if sum(x)==-20 else x for x in a if sum(x)==-20]+[x for x in a if sum(x)<=0]
    for name,u in zip('DLQR',(D,L,change(D),change(L))):
        A=np.array(u,dtype=np.int64)
        assert A.shape==(40,5)
        assert (A.sum(axis=0)==0).all() and (A.T@A==1600*np.eye(5,dtype=int)).all()
        assert ((A@A.T-100*np.eye(40,dtype=int))<=100).all() and ((A*A).sum(axis=1)==200).all()
        yield name,A

def minors(a):
    """Alternating four by four minors of matrices of differences."""
    n=len(a)
    out=np.zeros((n,5),dtype=np.int64)
    for j in range(5):
        cols=[i for i in range(5) if i!=j]
        for p in it.permutations(cols):
            sign=(-1)**(j+sum(x>y for x,y in it.combinations(p,2)))
            out[:,j]+=sign*a[:,0,p[0]]*a[:,1,p[1]]*a[:,2,p[2]]*a[:,3,p[3]]
    return out

def vertices(A,k):
    # For each possible violation set B, enumerate all vertices with that set.
    idx=it.combinations(range(40),5)
    counts=Counter(); book=defaultdict(set)
    for ids in iter(lambda:list(it.islice(idx,24000)),[]):
        a=A[ids,:]
        u=minors(a[:,1:]-a[:,0:1])
        h=(u*a[:,0]).sum(axis=1)
        u*=np.sign(h)[:,None]; h=np.abs(h)
        bad=u@A.T>h[:,None]
        n=bad.sum(axis=1)
        counts.update(n[h>0].tolist()); counts[-1]+=int((h==0).sum())
        for i in np.flatnonzero((n<=k)&(h>0)):
            # Vertex is 100*u/h. Normalize to a canonical integer tuple.
            v=tuple(map(int,u[i]*100))+(int(h[i]),)
            b=gcd(*v)
            book[tuple(np.flatnonzero(bad[i]).tolist())].add(tuple(x//b for x in v))
    assert sum(counts.values())==658008
    return counts,book

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def sq(x): return dot(x,x)

def partition(A,k,book):
    # Code vectors and all vertices are now in Python integers.
    a=A.tolist()
    ex=defaultdict(list)
    peak=[0]*(k+1)
    for bad,vs in book.items():
        for v in vs:
            f=Fraction(sq(v[:5]),200*v[5]**2)
            peak[len(bad)]=max(peak[len(bad)],f)
            if f>=1:
                if len(bad)<=2:
                    assert len(bad)==1 and v[:5]==tuple(a[bad[0]]) and v[5]==1
                else: ex[bad].append(v)
    assert peak[0]==Fraction(5,8)
    print('peak',*peak, 'nonseed exceptions',Counter(len(key) for key in ex),flush=True)
    return ex

def cases(ex,k):
    result=defaultdict(list)
    for ids in ex:
        for tail in it.combinations(set(range(40))-set(ids),k-len(ids)):
            result[tuple(sorted(ids+tail))].append(ids)
    return result

def items(b,arr):
    for j in range(len(b)+1):
        for d in it.combinations(b,j): yield from arr.get(d,())

def check_center(w,cap,v,neighbors):
    if not any(w): return False
    # Test whether cap axis w covers this external vertex and its incident
    # edges down to where each edge reaches the sphere.
    p,b=v[:5],v[5]
    h=dot(p,w)-cap*b
    if h<=0: return False
    if sq(p)==200*b*b: return True
    for u in neighbors:
        q,c=u[:5],u[5]
        l=cap*c-dot(q,w)
        if l>0 and sq([l*x+h*y for x,y in zip(p,q)])>=200*(l*b+h*c)**2:
            return False
    return True

def clip(raw,w,cap,j):
    # Keep w.x <= cap. Common active constraints at edge endpoints have
    # rank >= 4, so retaining all pairs with >= 4 shared constraints is safe.
    # Points in the interior of a crossing segment have exactly the shared
    # old equalities, plus the new cutting plane.
    above=[];below=[]
    for v in raw:
        h=dot(v[:5],w)-cap*v[5]
        (above if h>0 else below).append((v,h))
    out={v:raw[v] | (0 if h else 1<<j) for v,h in below}
    for p,h in above:
        for q,d in below:
            if d==0:continue
            inter=(raw[p]&raw[q])
            if inter.bit_count()<4:continue
            t=tuple(h*y-d*x for x,y in zip(p,q))
            g=gcd(*t)
            out[tuple(v//g for v in t)]=inter|(1<<j)
    return out

def axis(a,ids):
    w=tuple(10000*sum(t) for t in zip(*(a[i] for i in ids)))
    assert sq(w)>0
    return w

def three_caps(a,idx,vs,active,mask):
    triples=[set(b) for b in idx if len(b)==3]
    w=sorted(triples[0]^triples[1])
    assert len(w)==2 and 174**2>150*200
    raw={v:active[v]&~mask for v in vs}
    for j,i in enumerate(w):
        raw=clip(raw,a[i],174,40+j)
    ids=triples[0]|triples[1] if len(idx)==2 else triples[0]&triples[1]
    center=axis(a,ids)
    cut=1+isqrt(400*sq(center)//3)
    assert 3*cut**2>400*sq(center)
    for v in raw:
        if sq(v[:5])<200*v[5]**2:continue
        if v[5]==1 and list(v[:5]) in a: continue
        if not check_center(center,cut,v,(u for u in raw if (raw[u]&raw[v]).bit_count()>=4)): return False
    return True

def cap_test(A,k,book,ex):
    a=A.tolist()
    active={v:sum(1<<j for j,y in enumerate(a) if dot(v[:5],y)==100*v[5]) for vs in book.values() for v in vs}
    catalog=cases(ex,k)
    unfinished=[]; solved=Counter()
    print('cases',k,len(catalog),flush=True)
    for b,idx in catalog.items():
        pts=list(items(b,ex));mask=sum(1<<j for j in b)
        vs=list(items(b,book))
        neighbors=[(v,[u for u in vs if (active[v]&active[u]&~mask).bit_count()>=4]) for v in pts]
        w=axis(a,set(it.chain.from_iterable(idx)))
        cap=1+isqrt((k+2)*100*sq(w)//(k+1))
        assert (k+1)*cap**2>(k+2)*100*sq(w)
        if all(check_center(w,cap,v,N) for v,N in neighbors):
            solved["one cap"]+=1
        elif k==4 and len([j for j in idx if len(j)==3])==2 and three_caps(a,idx,vs,active,mask):
            solved["three caps"]+=1
        else:
            unfinished.append((b,idx))
    print("solved",solved,"unfinished",len(unfinished),flush=True)
    assert not unfinished and sum(solved.values())==len(catalog)

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions (omit -O).")
    for name,A in seeds():
        counts,book=vertices(A,4)
        print(name,"singular",counts[-1],"by depth",[counts[j] for j in range(5)],flush=True)
        ex=partition(A,4,book)
        for k in (3,4):cap_test(A,k,book,{b:v for b,v in ex.items() if len(b)<=k})
    print("PASS. No 41-code shares 36 or more points with any of the four seeds.")
