"""Boundary and small-disk calculations for five-cuts through a marked edge.
All positions are numbered in the order of the six-sided disk. Reindex the
five ends on the other side to the same order (four spokes followed by m).
"""
from itertools import combinations
from collections import Counter
from cuts import (OUT, W6, bit, names, labels, check, disks, extends, project,
                  coordinates, prune, toroidal)
import json

def to_mask(ws):
    m=0
    for w in ws:
        m|=project(w)
    return m

def core(m):
    """Delete pairs incident with a degree-one point until stable."""
    while True:
        es=labels(m)
        d=Counter(''.join(es))
        q=sum(bit(x+y) for x,y in es if d[x]>=2 and d[y]>=2)
        if q==m:
            return m
        m=q

def predicates():
    n=6
    ds=disks(tuple(range(n)))
    tests=[{w for w in W6 if extends(w,d)} for d in ds]
    # One fold of the undissected hexagon. The resulting region boundaries
    # have sizes 2+4 or 3+3. Take the first copy of each merged vertex.
    for i,j in combinations(range(n),2):
        if j-i in (1,n-1):
            continue
        for s in disks(tuple(range(i,j))):
            for t in disks(tuple(range(j,n))+tuple(range(i))):
                tests.append({w for w in W6 if coordinates(w)[i]==coordinates(w)[j]
                              and extends(w,s+t)})
    check(len(tests)==66)
    return tests

def masks():
    tests=predicates()
    accepted=[]
    clashes=[]
    for m in range(1024):
        T=prune(w for w in W6 if not (project(w)&~m))
        if all(t&T for t in tests):
            accepted.append(m)
            opp=core(m^1023)
            if opp:
                check(toroidal(opp))
                clashes.append(dict(bound=names(m),opponent=names(opp),reached=names(to_mask(T))))
    check(len(accepted)==170 and len(clashes)==5)
    # Independent sanity check of degree peeling against all actual subsets.
    for m in range(1024):
        q=0
        for s in range(1,1024):
            if not s&~m and toroidal(s):
                q|=s
        check(q==core(m))
    return accepted,clashes

def cyc(v):
    return list(zip(v,v[1:]+v[:1]))

def edge(i,j):
    return tuple(sorted((i,j)))

def shapes():
    rim=tuple(range(6))
    bd={edge(i,j) for i,j in cyc(rim)}
    for d in disks(rim):
        tris=[]
        ch={edge(i,j) for f in d for i,j in cyc(f)}-bd
        q=6
        for f in d:
            if len(f)==3:
                tris.append(tuple(f))
            else:
                tris.extend((i,j,q) for i,j in cyc(f))
                q+=1
        yield (' '.join(f'{i}{j}' for i,j in sorted(ch)) or 'wheel'),tris,ch
    # Chordless disks with two interior vertices. Vertices 6 and 7
    # are adjacent. Distinct junctions are i,j. Neither gap can be 1.
    for i,j in combinations(rim,2):
        if j-i in (1,5):
            continue
        tris=[(i,6,7),(j,6,7)]
        tris+=[(x,y,6 if i<=x<j else 7) for x,y in cyc(rim)]
        yield f'double{i}{j}',tris,set()

def rim_words(T):
    vertices=set(v for t in T for v in t)
    E={edge(i,j) for t in T for i,j in cyc(t)}
    n=len(vertices)
    def coloring(P):
        if any(P[i]==P[j] for i,j in E if j<len(P)):
            return False
        if len(P)==n:
            return True
        return any(coloring(P+[x]) for x in range(4))
    return {w for w in W6 if coloring(coordinates(w))}

def analyze(name,T,chords):
    inc={}
    for i,t in enumerate(T):
        for x,y in cyc(t):
            inc.setdefault(edge(x,y),[]).append(i)
    rim=[]
    for i in range(6):
        a,=inc[edge(i,(i+1)%6)]
        rim.append(a)
    s=len(T) # the split vertex incident with 1 and 4
    A=[[] for _ in range(s+1)]
    def link(i,j):
        A[i].append(j)
        A[j].append(i)
    for l in inc.values():
        if len(l)==2:
            link(*l)
    link(s,rim[1]);link(s,rim[4])
    simple=all(i not in r and len(set(r))==len(r) for i,r in enumerate(A))
    independent=len({rim[i] for i in (0,2,3,5)})==4
    # The other two opposite edges of the square are present outside the disk.
    legal=not (chords&{(1,5),(2,4)}) and simple and independent
    M=to_mask(rim_words(T))
    free=core(1023^M)
    viable=legal and bool(free)
    def paths(u,v,seen):
        if u==v:
            yield [u]
        elif u not in seen:
            for t in A[u]:
                for r in paths(t,v,seen|{u}):
                    yield [u]+r
    walked=[(s,*p) for p in paths(*A[s],{s})]
    lens=sorted(map(len,walked))
    if viable:
        check(5 in lens and s<=8)
        check(all(len(set(A[i])&set(A[j]))==0 for i in range(s+1) for j in A[i]))
        if s==6:
            u,v=[i for i,r in enumerate(A) if len(r)==3]
            check(sorted(len(p)-1 for p in paths(u,v,set()))==[2,3,3])
        if s==8:
            check(name in ('double14','double25'))
    return dict(shape=name,d=s,valid=legal,projection=names(M),remaining=names(free),
                viable=viable,cycles_through_split=lens,triangles=T,adjacency=A)

def main():
    A,C=masks()
    rows=[analyze(*x) for x in shapes()]
    check(len(rows)==54)
    for t in C:
        R={s['shape'] for s in rows if s['shape'] in ('wheel','double14','double25')
           and not set(s['projection'].split())&set(t['opponent'].split())}
        check(R)
        t['replacement']=sorted(R)
    bins=lambda R:dict(sorted(Counter(r['d'] for r in R).items()))
    counts=[bins(rows),bins(r for r in rows if r['valid']),bins(r for r in rows if r['viable'])]
    data=dict(order=labels(1023),tests=66,accepted=A,conflicts=C,counts=counts,shapes=rows)
    (OUT/'hex_disk.json').write_text(json.dumps(data,indent=1)+'\n')
    print('66 tests,',len(A),'masks,',len(C),'conflicts')
    for t in C:
        print(t)
    print(counts)
    print(' '.join(r['shape'].replace(' ','-') for r in rows if r['viable']))

if __name__=='__main__':
    main()
