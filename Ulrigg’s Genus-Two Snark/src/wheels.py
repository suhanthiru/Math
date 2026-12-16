"""Intersecting K5s in a torus patch. Exhaust labelled gluings of the links.

Color letters label edges, not vertices. In the final hexagon a vertex
that occurs twice is split open. No vertex-color equality is assumed.
"""
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
import json
from maps import walk, adjacent, trace, canon, check, OUT
from cuts import W6, norm, disks, extends, prune

FIRST=[1,2,3,4]
LETTER=dict(A='1212',B='1122',C='1221',D='1111')
REGULAR=('AB','AC','BCD')
SPECIAL=('AB','AC','BC')

def maps(k):
    for common in combinations(FIRST,k):
        nbr=list(common)+list(range(6,10-k))
        E=set(combinations(range(5),2))|set(combinations(sorted(nbr+[5]),2))
        adj=adjacent(10-k,E)
        for tail in permutations(nbr[1:]):
            U=[nbr[0],*tail]
            triangles=[canon([z,a,b]) for z,link in [(0,FIRST),(5,U)] for a,b in walk(link)]
            if len(set(d for tri in triangles for d in walk(tri)))<24:continue
            choices=[]
            for v,row in enumerate(adj):
                must={f[i-1]:f[(i+1)%3] for f in triangles for i,x in enumerate(f) if x==v}
                choices.append([r for p in permutations(row[1:]) for r in [[row[0],*p]]
                    if all(must.get(a,b)==b for a,b in walk(r))])
            for rot in product(*choices):
                faces=trace(rot)
                if len(faces)+len(adj)!=len(E):continue
                for f in triangles:
                    faces.remove(list(f))
                yield U,rot,sorted(faces,key=len)

def sequence(f):
    return [tuple(sorted(x)) for x in walk(f)]

@lru_cache(None)
def colors(s):
    return sorted({tuple(p[int(i)-1] for i in LETTER[t]) for p in permutations('123') for t in s})

def projection(links,types,H):
    # Any realization of one of the indicated words per quadrilateral suffices.
    E=list(map(sequence,links))
    R=sequence(H)
    check(set(Counter(sum(E,[])+R).values())=={2})
    def fill(i,D):
        if i==len(E):
            yield norm(D[e] for e in R)
            return
        for word in colors(types[i]):
            if not i and word!=tuple(norm(word)):continue
            if all(D.get(e,c)==c for e,c in zip(E[i],word)):
                yield from fill(i+1,D|dict(zip(E[i],word)))
    return set(fill(0,{}))

def matchings(ports):
    if not ports:
        yield ();return
    for i in range(1,len(ports)):
        for tail in matchings(ports[1:i]+ports[i+1:]):
            yield ((ports[0],ports[i]),)+tail

@lru_cache(None)
def arbitrary(w):
    tests=[]
    for h in (1,2,3):
        ports=[j for j,c in enumerate(w) if int(c)!=h]
        tests.append([{norm(int(c)^h if j in pair else int(c) for j,c in enumerate(w))
                      for pair in M} for M in matchings(ports)])
    return tests

def relax(S):
    # We only require switches on single paths here.
    while True:
        T={w for w in S if all(any(out<=S for out in choices) for choices in arbitrary(w))}
        if S==T:return S
        S=T

TESTS=[{w for w in W6 if extends(w,d)} for d in disks(tuple(range(6)))]

def mask(S):
    return sum(1<<W6.index(w) for w in S)

def compute():
    report=[]
    for k,expected in enumerate((0,8,8,0),1):
        stats=Counter()
        systems=[]
        for U,r,faces in maps(k):
            *small,H=faces
            check([len(f) for f in faces]==[4]*(4-k)+[6])
            check(all(len(set(sequence(f)))==len(f) for f in faces))
            check(all(len(set(f))==4 for f in small))
            tests=[]
            for q in range(len(small)+1):
                special=q==len(small)
                cases=[SPECIAL if j==q else REGULAR for j in range(len(small))]
                for words in product(*cases):
                    S=projection([FIRST,U,*small],('BCD','BCD',*words),H)
                    check(S<=set(W6))
                    T=set(W6)-S
                    left=relax(T) if special else prune(T)
                    miss=next((i for i,c in enumerate(TESTS) if not c&left),None)
                    check(not left if special else miss is not None)
                    tests.append([q,*words,mask(S),mask(left),miss])
                    stats['special_hexagon' if special else 'ordinary_hexagon']+=1
                    if left:stats['nonempty_fixed_point']+=1
            systems.append(dict(second=U,rot=r,regions=faces,tests=tests))
        check(len(systems)==expected)
        print(k,len(systems),dict(stats))
        report.append(dict(k=k,counts=stats,systems=systems))
    return report

if __name__=='__main__':
    (OUT/'wheels.json').write_text(json.dumps(compute(),separators=(',',':'))+'\n')
