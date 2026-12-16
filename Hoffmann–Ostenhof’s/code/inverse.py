"""Test every branch of the even inverse-pair Cayley argument.

Composition convention: points act on the right. A group element is the
tuple of its images, stored as bytes for fast composition. No group or
graph package is required.
"""
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path
import argparse, json

from flows import valid

def require(b,*context):
    if not b:raise ValueError(context)

@lru_cache(None)
def padding(n):return bytes(range(n,256))
def mul(p,q):
    return p.translate(q+padding(len(q)))
def inverse(x):
    v=bytearray(len(x))
    for j,i in enumerate(x):v[i]=j
    return bytes(v)
def powers(x):
    p=[bytes(range(len(x)))]
    for g in p:
        h=mul(g,x)
        if h==p[0]:return p
        p.append(h)
def cycles(*sizes):
    perm=[]
    for k in sizes:
        j=len(perm)
        perm.extend(range(j+1,j+k))
        perm.append(j)
    return bytes(perm)
def involutions(k):
    def build(p):
        try:i=p.index(-1)
        except ValueError:
            if p!=list(range(k)):yield bytes(p)
            return
        for j in range(i,k):
            if p[j]<0:
                p[i]=j;p[j]=i
                yield from build(p)
                p[i]=p[j]=-1
    yield from build([-1]*k)
def partitions(n,k=1):
    if not n:
        yield ()
    for j in range(k,n+1):
        for p in partitions(n-j,j):yield (j,)+p

def pair(u,v):return (u,v) if u<v else (v,u)
def all_edges(vertices,x,a):
    index={g:i for i,g in enumerate(vertices)}
    A=set()
    F=set()
    for i,g in enumerate(vertices):
        A.add(pair(i,index[mul(g,a)]))
        F.add(pair(i,index[mul(g,x)]))
    require(not (A & F) and len(A)*2==len(F)==len(vertices))
    return index,A,F
def components(factor,n):
    adj=[[] for _ in range(n)]
    for u,v in sorted(factor):
        adj[u].append(v);adj[v].append(u)
    require(all(len(L)==2 for L in adj))
    seen=set()
    for v in range(n):
        if v in seen:continue
        C=[v]
        seen.add(v)
        while True:
            u=next((t for t in adj[C[-1]] if t not in seen),None)
            if u is None:break
            C.append(u);seen.add(u)
        require(len(C)%2==0 and v in adj[C[-1]])
        yield C
def test(x,a):
    identity=bytes(range(len(x)))
    X=powers(x);n=len(X)
    require(n>2 and n%2==0 and mul(a,a)==identity and a!=identity)
    Xset=set(X)
    r=mul(mul(mul(x,a),inverse(x)),a)
    R=powers(r)
    D=R+[mul(g,a) for g in R]
    Y=powers(mul(x,a))
    rotated=set(R)&Xset
    I=Xset&set(D)
    Z=Xset&set(Y)
    q=n//len(I); t=n//len(Z)
    group=[identity];seen={identity}
    for g in group:
        for h in (mul(g,x),mul(g,a)):
            if h not in seen:
                group.append(h);seen.add(h)
    count=len(group)
    index,A,F=all_edges(group,x,a)
    e=lambda g,h:pair(index[g], index[h])
    def bip():
        color={0:0}
        queue=[0];adj=[[] for _ in group]
        for u,v in A|F:adj[u].append(v);adj[v].append(u)
        for u in queue:
            for v in adj[u]:
                if v not in color:color[v]=1-color[u];queue.append(v)
                if color[u]==color[v]:return False
        return len(queue)==count
    rec=dict(order=count,n=n,rotations=len(R),q=q,t=t)
    mode=1
    if a in Xset:
        branch='cyclic';mode=0
    elif r in Xset:
        branch='normal';mode=-1
    elif len(I)>len(rotated):
        require(len(I)==2 and X[q] not in R)
        i=R.index(mul(X[q],a))
        require(gcd(i,len(R))==gcd(i-1,len(R))==1)
        if gcd(2*i-1,len(R))==1:branch='reflection-chord'
        else:
            require((n//2)%2==1)
            branch='reflection-bipartite';mode=-1
    elif len(I)<=2:
        branch='rotation-small'
    else:
        require(abs(q-t)>=2)
        if t<q:branch='central-translate'
        else:
            branch='inverted-translate';mode=2
            require(len(Y)%2==0 and Y.index(X[t%n])%2==0)
    rec.update(branch=branch,bipartite=bip())
    if mode==-1:
        require(rec['bipartite'])
        return rec
    if mode==0:
        newF=F;chord=e(identity,a)
    else:
        L=D if mode==1 else Y
        xv=[mul(g,x) for g in L]
        require(len(set(L+xv))==2*len(L))
        removed={e(g,h) for g,h in zip(L,xv)}
        added={e(g,mul(g,a)) for g in L+xv}
        require(removed<=F and added<=A and len(added)==len(removed)==len(L))
        S={index[g] for g in L+xv}
        adj={v:[] for v in S}
        for v,w in removed|added:adj[v].append(w);adj[w].append(v)
        require(all(len(z)==2 for z in adj.values()))
        queue=[0];seen={0}
        for v in queue:
            for w in adj[v]:
                if w not in seen:queue.append(w);seen.add(w)
        require(seen==S)
        newF=(F-removed)|added
        if branch=='central-translate':
            chord=e(X[t+1],mul(mul(x,a),X[t]))
        elif branch=='inverted-translate':
            chord=e(X[q+1],mul(mul(x,a),X[-q]))
        else:chord=e(identity,x)
    require(chord in A|F and chord not in newF)
    colors={d:3 for d in A|F}
    C=None
    for c in components(newF,count):
        if chord[0] in c:C=c
        for j,u in enumerate(c):colors[pair(c[j-1],u)]=1+j%2
    require(C is not None and chord[1] in C)
    edges=sorted(A|F)
    require(valid(count,edges,[colors[d] for d in edges]))
    k,l=sorted(C.index(u) for u in chord)
    colors[chord]=0
    for j in range(k,l):colors[pair(C[j],C[j+1])]^=3
    require(valid(count,edges,[colors[d] for d in edges],edges.index(chord)))
    rec.update(chord=list(chord),length=len(C))
    return rec

def direct(xs):
    p=[]
    for x in xs:
        shift=len(p)
        p.extend(shift+j for j in x)
    return bytes(p)
def targeted():
    # Dihedral and cyclic direct factors force intersections of different sizes.
    for n in (4,6):
        x=cycles(n)
        a=bytes([1,0]+list(range(2,n)))
        for h in [5,7]:
            for k in [1,11]:
                yield (direct([x,cycles(h),cycles(k)]),
                       direct([a,bytes((-i)%h for i in range(h)),bytes(range(k))]))
    # Affine permutations, x acts by multiplication and a by a reflection.
    for m in (5,7,13,21):
        for j in range(2,m):
            if gcd(m,j)!=1:continue
            x=bytes(i*j%m for i in range(m))
            if len(powers(x))>2 and len(powers(x))%2==0:
                yield x,bytes((1-i)%m for i in range(m))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--degree',type=int,default=6)
    args=p.parse_args()
    counts=Counter(); cases=[];maximum=0
    def run(x,a,kind):
        global maximum
        result=test(x,a)
        maximum=max(maximum,result['order'])
        if result['branch'] not in counts or kind=='targeted':
            cases.append(dict(kind=kind,x=list(x),a=list(a),**result))
        counts[result['branch']]+=1
    for x,a in targeted():run(x,a,'targeted')
    print('targeted examples',dict(counts),flush=True)
    for k in range(4,args.degree+1):
        for parts in partitions(k):
            x=cycles(*parts)
            if len(powers(x))<=2 or len(powers(x))%2:continue
            for a in involutions(k):run(x,a,'cycle type')
        print('through degree',k,sum(counts.values()),flush=True)
    require(len(counts)==7,counts)
    print(sum(counts.values()),'pairs, largest group',maximum,flush=True)
    print(dict(sorted(counts.items())))
    Path('certificates/inverse.json').write_text(
        json.dumps(dict(degree=args.degree,counts=dict(counts),largest=maximum,
                        cases=cases),indent=1,sort_keys=True)+'\n',encoding='utf-8')
