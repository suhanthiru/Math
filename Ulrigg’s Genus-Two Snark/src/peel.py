"""Undo pentagon fans in every retained toroidal arm. Rim = cyclic vertices.
Reads independent zero-based rotation data in differential.json or armsNN.txt.
"""
import json
from itertools import combinations
from collections import Counter
from maps import OUT, audit, trace, walk, check
from cuts import norm, singles
from differential import modify

R2=set('03 04 12 14 23'.split())
R3=set('02 04 13 14 24 34'.split())
def edge(i,j):
    return min(i,j),max(i,j)

def patch(r):
    a=audit(r)
    check(a['genus']==1 and a['weak'])
    face={e:i for i,f in enumerate(trace(r)) for e in walk(f)}
    pieces=[tuple(face[v,w] for w in row) for v,row in enumerate(r)]
    return pieces[1:],list(pieces[0])

def boundary(T,B):
    C=Counter(edge(i,j) for t in T for i,j in walk(t))
    check(set(C.values())=={1,2})
    check(set(p for p,n in C.items() if n==1)=={edge(*p) for p in walk(B)})
    check(len(set(B))==len(B))
    V=set(x for t in T for x in t)
    check(len(V)-len(C)+len(T)==-1)
    for v in V:
        nbr={}
        for t in T:
            if v in t:
                x,y=set(t)-{v}
                nbr.setdefault(x,set()).add(y);nbr.setdefault(y,set()).add(x)
        sizes=sorted(map(len,nbr.values()))
        k=2 if v in B else 0
        check(sizes==[1]*k+[2]*(len(nbr)-k))
        seen=set();L=[next(iter(nbr))]
        while L:
            x=L.pop()
            if x not in seen:
                seen.add(x)
                L.extend(nbr[x])
        check(seen==set(nbr))

def remove(T,B,i,n):
    """Remove all n triangles on B[i] if they form the required fan."""
    v=B[i]
    C=[t for t in T if v in t]
    if len(C)!=n:
        return None
    seq=[B[i-1]]
    while C:
        ok=[t for t in C if seq[-1] in t]
        check(len(ok)==1)
        t=ok[0]
        C.remove(t)
        x,=set(t)-{v,seq[-1]}
        seq.append(x)
    check(seq[-1]==B[(i+1)%len(B)])
    if any(x in B for x in seq[1:-1]):
        return None
    return [t for t in T if v not in t],seq[1:-1]

def words(T,B):
    """Assign the three colors to the first triangle, then grow along edges."""
    def edges(t):
        return [edge(*p) for p in walk(t)]
    sets=list(map(edges,T))
    rim=edges(B)
    col=dict(zip(sets.pop(0),(1,2,3)))
    layers=[]
    used=set(col)
    while sets:
        t=max(sets,key=lambda r:sum(v in used for v in r))
        sets.remove(t)
        before=[x for x in t if x in used]
        after=[x for x in t if x not in used]
        check(before)
        layers.append((before,after))
        used.update(t)
    def rec(i):
        if i==len(layers):
            yield norm([col[x] for x in rim])
        else:
            have,need=layers[i]
            c={col[x] for x in have}
            if len(c)<len(have):
                return
            missing=list({1,2,3}-c)
            for m in [missing,missing[::-1]] if len(missing)==2 else [missing]:
                col.update(zip(need,m))
                yield from rec(i+1)
    return Counter(rec(0))

def candidates(r):
    T,B=patch(r)
    boundary(T,B)
    check(set(words(T,B))=={'1122','1221'})
    for s in [1,-1]:
        for j in range(4):
            # V3,fresh,V1,V2 in the square obtained by F_{3,3}
            P=[B[(s*i+j)%4] for i in range(4)]
            a=remove(T,P,1,3)
            if a is None:
                continue
            U,(x4,x0)=a
            C=[x0,P[2],P[3],P[0],x4]
            boundary(U,C)
            q3=words(U,C)
            S3={singles(w) for w in q3}
            b=remove(U,C,1,2)
            yield dict(length=len(U),kind='R3',match=S3==R3,words=q3,
                       faces=U,boundary=C,can_peel=b is not None)
            if b is not None and S3==R3:
                V,(x1,)=b
                D=[C[0],x1]+C[2:]
                boundary(V,D)
                q2=words(V,D)
                S2={singles(w) for w in q2}
                yield dict(length=len(V),kind='R2',match=S2==R2,words=q2,
                           faces=V,boundary=D)

def small():
    for arm in json.loads((OUT/'differential.json').read_text())['arms']:
        code,pair=arm['code'],arm['marks']
        r=modify(code,pair)
        for M in arm['maps']:
            signs=int(M['flip'],16)
            rot=[a[::-1] if v and signs>>(v-1)&1 else a for v,a in enumerate(r)]
            yield code,pair,rot

def larger(n):
    for line in (OUT/f'arms{n}.txt').read_text().splitlines():
        code,i,j,sm=line.split()
        pair=[int(i),int(j)]
        r=modify(code,pair)
        signs=int(sm,16)
        check(signs>>n==0)
        rot=[a[::-1] if v and signs>>(v-1)&1 else a for v,a in enumerate(r)]
        yield code,pair,rot

def report(L,n):
    occ=Counter(); examples={}
    for code,pair,rot in L:
        occ['maps']+=1
        for c in candidates(rot):
            key=c['kind']
            occ[key+'_removals']+=1
            if c['match']:
                occ[key+'_matches']+=1
                examples.setdefault(key,dict(S=code,marks=pair,rotation=rot,**c))
    (OUT/f'peel{n}.json').write_text(json.dumps(dict(counts=occ,examples=examples),indent=1)+'\n')
    print(n,occ,flush=True)

if __name__=='__main__':
    import sys
    report(small(),20)
    for n in map(int,sys.argv[1:]):
        report(larger(n),n)
