"""Exact disk and punctured-torus boundary tests at 5-cuts, stdlib only.

The polygon coordinates for a word w are vertices 0..n-1. Its ith letter
labels the edge from i to (i+1)%n. All sets use global color renaming only.
"""
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
from maps import check, OUT
import json

def norm(w):
    lab={}
    return ''.join(str(lab.setdefault(c,len(lab)+1)) for c in w)

def words(n):
    # Klein sum zero
    return [''.join(s) for s in product('123',repeat=n)
            if all(s.count(c)%2==n%2 for c in '123') and norm(s)==''.join(s)]

W5=words(5)
W6=words(6)

def singles(w):
    return ''.join(str(j) for j,c in enumerate(w) if w.count(c)==1)
P=sorted(map(singles,W5))
check(len(P)==10 and len(W6)==31)

def bit(pair):
    return 1<<P.index(pair)

def support(ws):
    m=0
    for w in ws:
        m|=bit(singles(w))
    return m

def labels(m):
    return [p for i,p in enumerate(P) if m>>i&1]

def names(m):
    return ' '.join(labels(m))

def coordinates(w):
    v=[0]
    for x in w:
        v.append(v[-1]^int(x))
    check(v.pop()==0)
    return v

@lru_cache(None)
def disks(v):
    # Enumerate every dissection, by its face next to the edge (last,first).
    # Digons here are empty intervals. No edge of a triangle is subdivided.
    if len(v)<3:
        return ((),)
    all_sets=[]
    for i in range(1,len(v)-1):
        for mid in combinations(range(1,len(v)-1),i):
            pos=(0,)+mid+(len(v)-1,)
            face=tuple(v[j] for j in pos)
            pieces=[disks(v[x:y+1]) for x,y in zip(pos,pos[1:])]
            for sub in product(*pieces):
                all_sets.append((face,)+sum(sub,()))
    return tuple(all_sets)

def extends(w,dissection):
    # Triangulate each polygon of length >3 by a fresh center. Vertex
    # colors obtained by adding a constant give the same test.
    v=coordinates(w)
    for face in dissection:
        if any(v[i]==v[j] for i,j in zip(face,face[1:]+face[:1])):
            return False
        if len(face)>3 and len({v[i] for i in face})==4:
            return False
    return True

@lru_cache(None)
def noncrossing(p):
    if not p:
        return ((),)
    return tuple(((p[0],p[j]),)+x+y
                 for j in range(1,len(p),2)
                 for x in noncrossing(p[1:j])
                 for y in noncrossing(p[j+1:]))

def moves(w,a,b):
    ports=tuple(i for i,c in enumerate(w) if c in (a,b))
    for M in noncrossing(ports):
        results=[w]
        for u,v in M:
            for state in results.copy():
                z=list(state)
                for j in (u,v):
                    z[j]=a if z[j]==b else b
                results.append(''.join(z))
        yield frozenset(map(norm,results))

@lru_cache(None)
def options(w):
    return tuple(tuple(moves(w,a,b)) for a,b in combinations('123',2))

def prune(S):
    S=set(S)
    while True:
        U={w for w in S if all(any(out<=S for out in choices) for choices in options(w))}
        if S==U:
            return S
        S=U

def toroidal(m):
    # At five the unrestricted Kempe condition is minimum degree two
    # at each nonisolated vertex of the singleton-pair graph.
    return m and 1 not in Counter(''.join(labels(m))).values()

def leftmove(m,p):
    return sum(bit(''.join(sorted(str(p[int(i)]) for i in xy))) for xy in labels(m))

def canonical(a,b):
    L=[]
    for sgn in (1,-1):
        for j in range(5):
            perm=[(sgn*k+j)%5 for k in range(5)]
            x,y=leftmove(a,perm),leftmove(b,perm)
            L.extend([(x,y),(y,x)])
    return min(L,key=lambda z:tuple((x.bit_count(),names(x)) for x in z))

def fan(S,i,k):
    T=set()
    for w in S:
        t=w[i:]+w[:i]
        for p in '123':
            q=int(p)
            for c in t[:k]:
                q^=int(c)
                if not q:
                    break
            if q:
                T.add(norm(p+str(q)+t[k:]))
    return T

def five():
    ds=disks(tuple(range(5)))
    check(len(ds)==11)
    masks=[support(w for w in W5 if extends(w,d)) for d in ds]
    folds=[support(w for w in W5 if w[i]==w[i-1]) for i in range(5)]
    ok=[i for i in range(1,1024) if toroidal(i) and all(i&m for m in masks)]
    ok2=[i for i in ok if all(i&m for m in folds)]
    pairs={(i,j) for i in ok for j in ok if not i&j}
    sharp={(i,j) for i in ok2 for j in ok2 if not i&j}
    reps={canonical(i,j) for i,j in sharp}
    check((len(ok),len(pairs),len({canonical(i,j) for i,j in pairs}))==(302,120,10))
    check(len(reps)==2)
    R=[('01 02 13 24 34','03 04 12 14 23'),('01 03 12 23','02 04 13 14 24 34')]
    check({(names(x),names(y)) for x,y in reps}==set(R))
    (L2,T2),(L3,T3)=[tuple({w for w in W5 if singles(w) in a.split()} for a in r) for r in R]
    check(fan(L3,0,2)==L2 and fan(L2,1,3)=={'1111','1212'})
    check(fan(T2,0,2)==T3 and fan(T3,3,3)=={'1122','1221'})
    # A chordless pentagonal disk with an incompatible nonempty ordinary
    # cubic 5-pole on the other side has the support of a pentagonal wheel.
    planar=[m for m in ok2 if support(prune(w for w in W5 if support([w])&m))==m]
    clashes=[(i,j) for i in planar for j in range(1,1024) if toroidal(j) and not i&j]
    check(len(clashes)==1 and names(clashes[0][0])=='01 04 12 23 34')
    return dict(tests=masks,folds=folds,torus_masks=len(ok),ordered_pairs=len(pairs),
        folded_masks=len(ok2),folded_pairs=len(sharp),representatives=R,
        planar_masks=len(planar),planar_conflicts=[[names(i),names(j)] for i,j in clashes])

def project(w):
    h=int(w[1])^int(w[4])
    if not h:
        return 0
    r=norm(w[0]+w[2]+w[3]+w[5]+str(h))
    check(r in W5)
    return support([r])

def hexagon():
    # w is read around u,a,b,u',c,d. u and u' are copies of one vertex.
    # The two exceptional boundary edges ab,cd enter the split vertex.
    ds=disks(tuple(range(6)))
    check(len(ds)==45)
    caps=[{w for w in W6 if extends(w,d)} for d in ds]
    # Identify u with b, add a diagonal to c, and conversely.
    folds=[{w for w in W6 if coordinates(w)[0]==coordinates(w)[k]!=coordinates(w)[6-k]}
           for k in (2,4)]
    def derotate(m):
        # Next disk starts on spoke b instead of a. Restore a,b,c,d order.
        return leftmove(m,[1,2,3,0,4])
    perm=[derotate(1<<i).bit_length()-1 for i in range(10)]
    check(sorted(perm)==list(range(10)))
    possible=[];actual=[];without=[]
    for m in range(1024):
        Q=prune(w for w in W6 if not project(w) or project(w)&m)
        if all(c&Q for c in caps):
            without.append(m)
            if all(f&Q for f in folds):
                possible.append(m)
                mask=0
                for w in Q:
                    mask|=project(w)
                if mask==m:
                    actual.append(m)
    def conflict(L):
        return [(i,j) for j in L for d in [derotate(j)] for i in L if not i&d]
    check(not conflict(possible))
    check(len(actual)==180)
    check(len(possible)>0)
    return dict(words=W6,order=P,projections=[project(w) for w in W6],
        caps=len(caps),folds=len(folds),rotation=perm,without_fold=len(without),
        clashes_without_fold=len(conflict(without)),allowed_supersets=possible,
        possible_exact=len(actual),ordered_clashes=0)

if __name__=='__main__':
    obj=dict(pentagon=five(),hexagon=hexagon())
    (OUT/'cuts.json').write_text(json.dumps(obj,indent=2)+'\n')
    print(obj['pentagon'])
    print({k:v if not isinstance(v,list) else len(v) for k,v in obj['hexagon'].items()})
