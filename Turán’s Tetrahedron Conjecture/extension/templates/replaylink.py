"""Exact independent finite tests for the layer link theorem.
Python 3.10+ standard library. No generated data or other local imports.
A sign bit 1 means the backward orientation. The three vertices of
layer j have indices 3*j,3*j+1,3*j+2. Rectangular masks are row-major.
"""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,combinations_with_replacement,product,permutations
from math import prod
import sys
if not __debug__:raise RuntimeError('assertions required')
V=range(3)
three=tuple(combinations(V,2))
pop=int.bit_count
Z=range(512)
def pairs(n):return tuple(combinations(range(n),2))
def arm(i,j):return 1<<(3*i+j)
def same(i,j):
    i,j=sorted([i,j])
    return 1<<(j*(j+1)//2+i)
def nextto(s,i,j):
    return (j-i)%3==1+(s>>(min(i,j)//3)&1)
@cache
def face(s,i,j,k):
    return len({a%3 for a in (i,j,k)})>1 and all(not (nextto(s,x,y) and nextto(s,x,z)) for x,y,z in ((i,j,k),(j,k,i),(k,i,j)))
def size(h):return sum(bool(h&same(i,j)) for i,j in product(V,repeat=2))
def tag(h):return sum(bool(h&same(i,i)) for i in V)-1
def transpose(g):return sum(arm(j,i) for i,j in product(V,repeat=2) if arm(i,j)&g)
@cache
def inner(s,d):
    return [m for m in range(64) if size(m)==d and not any(
        face(s,*t) and all(m&same(i,j) for i,j in combinations(t,2))
        for t in combinations_with_replacement(V,3))]
@cache
def compatible(si,sj,a,x):
    s=si+2*sj
    return all(not(a&same(i,j) and x&arm(i,k) and x&arm(j,k) and face(s,i,j,k+3))
               for i,j in combinations_with_replacement(V,2) for k in V)
@cache
def partners(si,sj,a,b,m):
    if m==6 and tag(a)*tag(b)!= -1:return ()
    return tuple(
        x for x in Z if pop(x)==m and compatible(si,sj,a,x) and reverse(si,sj,b,x))
@cache
def reverse(si,sj,b,x):
    s=si+2*sj
    return all(not(b&same(i,j) and x&arm(k,i) and x&arm(k,j) and face(s,k,3+i,3+j))
               for i,j in combinations_with_replacement(V,2) for k in V)
def diags(s,i,d,j,x,k,y):
    S=[s>>t&1 for t in V]
    def ok(a,j,x):
        return (compatible(S[i],S[j],a,x) if i<j else reverse(S[j],S[i],a,transpose(x)))
    return [a for a in inner(S[i],d) if ok(a,j,x) and ok(a,k,y)]
def tight(s,edges,lambdas):
    T={}
    for (i,j),e in zip(three,edges):T[i,j]=e;T[j,i]=transpose(e)
    for i in V:
        j,k=sorted(set(V)-{i})
        x,y=T[i,j],T[i,k]
        v=5*sum(lambdas)-lambdas[j]*pop(x)-lambdas[k]*pop(y)
        if v%lambdas[i]!=0 or not diags(s,i,v//lambdas[i],j,x,k,y):return False
    return True
def fibers():
    P=Counter()
    for s in range(2):
        assert sum(len(inner(s,d)) for d in range(6))==26
        assert not any(inner(s,d) for d in range(6,10))
        for d in (4,5):
            for a in inner(s,d):assert abs(tag(a))==5-d
    for si,sj in product(range(2),repeat=2):
        for m in range(6,10):
            for a,b in product(inner(si,10-m),inner(sj,10-m)):
                for x in Z:
                    if pop(x)==m and compatible(si,sj,a,x) and reverse(si,sj,b,x):
                        P[m]+=1
                        assert m==6 and tag(a)*tag(b)==-1
    assert P=={6:18}
    print('pair witnesses',dict(P),flush=True)

# A 512-bit integer represents all choices of a fourth point's neighbours.
FULL=(1<<512)-1
@cache
def clean(i,j,mask):
    if not mask:return FULL
    g=mask&-mask
    a,b=divmod(g.bit_length()-1,3)
    blocked=(1<<(3*i+a))|(1<<(3*j+b))
    return clean(i,j,mask^g)&sum(1<<f for f in Z if f&blocked!=blocked)
runs=defaultdict(int)
for f in Z:
    runs[tuple(pop((f>>(3*i))&7) for i in V)]|=1<<f
levels=[sum(m for w,m in runs.items() if sum(w)==k) for k in range(10)]
def collect(rows,tr):
    f=FULL
    for (i,j),a,b in zip(three,rows,tr):f&=clean(i,j,a&b)
    return f
def score(f):
    return next(k for k in range(9,-1,-1) if f&levels[k])
def options(f,k):
    return [u for u,m in runs.items() if f&m and sum(u)>=k]
def extra(s):
    # All higher-dimensional orders, with no canonicalisation of signs.
    patterns=set()
    for j,c in product(range(4),range(2)):
        layers=[i for i in range(4) if i!=j]
        w=sum((s>>i&1)<<k for i,k in enumerate(layers))+(c<<j)
        cols=[]
        for z in V:
            cols.append(tuple(sum(arm(u,v) for u,v in product(V,repeat=2)
                                  if face(w,3*layers[a]+u,3*layers[b]+v,3*j+z))
                              for a,b in three))
        patterns.add(tuple(sorted(cols)))
    return patterns
def examine(s,tri,typ,patterns,hist):
    T=[]
    for mat in patterns:
        F=tuple(collect(row,tri) for row in mat)
        U=tuple(map(score,F))
        T.append((sum(U),U,F))
    best=max(a for a,b,c in T)
    hist[typ,best]+=1
    if typ in (774,765):
        assert best<15;return 0
    if typ==666:
        assert best<=15
        if best==15:assert not tight(s,tri,(1,1,1))
        return 0
    assert typ==665 and best<=16
    if best<15:return 0
    center=2-next(i for i,t in enumerate(tri) if pop(t)==5)
    total=weighted=0
    for a,U,F in T:
        if a<15:continue
        for rows in product(*(options(f,15-a+u) for f,u in zip(F,U))):
            b=tuple(map(sum,zip(*rows)))
            if sum(b)<15 or max(b)>6:continue
            if b[center]==6 and b.count(6)>1:continue
            total=max(total,sum(b))
            weighted=max(weighted,sum(b)+b[center])
    lam=[1,1,1]
    if total>15:
        assert weighted<=20
        if weighted==20:
            lam[center]=2
            assert not tight(s,tri,lam)
        return 1
    if total==15:assert not tight(s,tri,lam)
    return 0
@cache
def possible(s,x,y):
    # Largest third mask allowed by the first two.
    return sum(arm(b,c) for b,c in product(V,repeat=2) if not any(
        x&arm(a,b) and y&arm(a,c) and face(s,a,3+b,6+c) for a in V))
def triangles():
    # For the first three layers only the first two signs enter.
    hist=Counter();over=Counter()
    Q={s:extra(s) for s in range(8)}
    for s in range(4):
        cnt=0
        for x,y in product(Z,repeat=2):
            u=possible(s,x,y)
            a,b,c=pop(x),pop(y),pop(u)
            cnt+=1<<c
            assert a+b+c<=18
            if a+b+c<17 or a>7 or b>7:continue
            z=u
            while z:
                t=pop(z)
                if t<=7 and a+b+t>=17:
                    row=sorted([a,b,t],reverse=True)
                    typ=sum(d*p for d,p in zip(row,(100,10,1)))
                    if typ in (774,765,666,665):
                        for sig in (s,s+4):over[typ]+=examine(sig,(x,y,z),typ,Q[sig],hist)
                z=(z-1)&u
        assert cnt==24300704
        possible.cache_clear()
        print('first sign bits',s,'compatible triples',cnt,flush=True)
    print('triples and maximum scores',sorted(hist.items()),'doubled',dict(over),flush=True)
    assert over[665]==24 and sum(over.values())==24
    assert [sum(n for (a,b),n in hist.items() if a==t) for t in (774,765,666,665)]==[1152,2880,552,30672]
def retained(s,choices,m):
    n=len(choices)
    views={}
    for p in combinations(range(n),3):
        views[p]=sum((s>>i&1)<<j for j,i in enumerate(p[:2]))
    for a in product(*choices):
        options=[partners(s>>i&1,s>>j&1,a[i],a[j],m(i,j)) for i,j in pairs(n)]
        for g in product(*options):
            x=dict(zip(pairs(n),g))
            if all(not x[j,k]&~possible(q,x[i,j],x[i,k]) for (i,j,k),q in views.items()):yield a,x
def distinct():
    bad=0
    for s,b in product(range(16),(1,2,3)):
        left={0,b}
        domains=[inner(s>>j&1,4) for j in range(4)]
        for _ in retained(s,domains,lambda i,j:5+int((i in left)==(j in left))):bad+=1
    print('parallel line pairs on two different lines',bad,flush=True)
    assert bad==0
def vectors(n):
    for row in product(product(range(-1,2),repeat=2),repeat=n):
        if n==1:
            if row!=((0,0),):continue
            w=(1,)
        elif n==2:
            if row[0]==(0,0) or any(sum(t) for t in zip(*row)):continue
            w=(1,1)
        else:
            def det(a,b):return a[0]*b[1]-a[1]*b[0]
            w=tuple(det(row[(j+1)%3],row[(j+2)%3]) for j in V)
            if max(w)<0:w=tuple(-x for x in w)
            if min(w)<=0:continue
        assert all(sum(x*y for x,y in zip(v,w))==0 for v in zip(*row))
        yield (*zip(*row),w)
@cache
def blocks(s,labels):
    d=tuple([a for a in inner(s>>j&1,5-abs(h)) if tag(a)==h] for j,h in enumerate(labels))
    n=len(labels)
    out=[]
    for a,x in retained(s,d,lambda i,j:5-labels[i]*labels[j]):
        F=0
        for j in range(3*n):
            for i in range(j+1):
                if (a[i//3]&same(i%3,j%3) if i//3==j//3 else x[i//3,j//3]&arm(i%3,j%3)):
                    F|=same(i,j)
        out.append(F)
    return out
@cache
def shadow(n,mask):
    loop=tuple(i for i in range(3*n) if mask>>i&1)
    return sum(same(i,j) for i,j in combinations_with_replacement(loop,2))
def intersect():
    for n in (1,2,3):
        count=tight=0
        for r,t,w in vectors(n):
            for s in range(1<<n):
                for F,G in product(blocks(s,r),blocks(s,t)):
                    count+=1
                    M=F&G
                    R=sum(w[i//3] for i in range(3*n) if M&same(i,i))
                    optimum=0
                    for u in range(1<<(3*n)):
                        if not M&shadow(n,u):
                            v=sum(w[i//3] for i in range(3*n) if u>>i&1)
                            optimum=max(optimum,v+R)
                    assert optimum<=2*sum(w)
                    tight+=optimum==2*sum(w)
        print('intersection',n,'ordered cases',count,'tight',tight,flush=True)
if __name__=='__main__':fibers();triangles();distinct();intersect()
