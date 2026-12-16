"""Independent wheel check. Complete unused darts, then assign colors to
the entire rim graph. Only use masks computed here when emitting Lean.
"""
from lean_cuts import (states, canonical, vertex, cells, expression, hit, hasall, matchings)
from maps import check, OUT, ROOT
from collections import Counter
from itertools import permutations,product,combinations
import json

def cycles(p):
    remaining=dict(p)
    out=[]
    while remaining:
        a=min(remaining)
        row=[]
        q=a
        while q in remaining:
            row.append(q)
            q=remaining.pop(q)
        if a!=q:return []
        out.append(row)
    return out

def ring(r):
    return [(r[i-1],r[i]) for i in range(len(r))]

def complete(A,B):
    arrows={(i,j) for c,R in [(0,A),(5,B)] for i,j in permutations([*R,c],2)}
    free=arrows.copy()
    forced={}
    for z,link in [(0,A),(5,B)]:
        for a,b in ring(link):
            t=[(a,b),(b,z),(z,a)]
            if not set(t)<=free:return
            free.difference_update(t)
            forced.update(ring(t))
    indices=set(v for u,v in arrows)
    # The leftover directed edges must form E - V - 8 circuits.
    nr=len(arrows)//2-len(indices)-8
    if len(free)<3*nr or nr<=0:return
    pieces=[]
    for v in sorted(indices):
        need=[e for e in free if e[1]==v]
        left=[e for e in free if e[0]==v]
        C=[]
        for p in permutations(left):
            done=forced|dict(zip(need,p))
            loc=cycles({a:d for (a,b),(c,d) in done.items() if b==v})
            if len(loc)==1:C.append((dict(zip(need,p)),loc[0]))
        pieces.append(C)
    for opts in product(*pieces):
        succ={e:f for part,_ in opts for e,f in part.items()}
        loops=cycles(succ)
        if len(loops)==nr:
            regions=[[i for i,j in step] for step in loops]
            key=tuple(tuple(row) for _,row in opts)
            yield key,regions

def between(A,B,small,H):
    def undirected(f):return [tuple(sorted(x)) for x in ring(f[1:]+f[:1])]
    outside=undirected(H)
    allrows=[undirected(r) for r in [A,B,*small]]
    inner=sorted(set(sum(allrows,[]))-set(outside))
    indices=outside+inner
    index=[[indices.index(e) for e in row] for row in allrows]
    states6=states(6)
    possible=Counter()
    lit={(1,2,1,2):'A',(1,1,2,2):'B',(1,2,2,1):'C',(1,1,1,1):'D'}
    for i,ext in enumerate(states6):
        for rest in product((1,2,3),repeat=len(inner)):
            word=ext+rest
            typ=tuple(lit.get(canonical(tuple(word[j] for j in row))) for row in index)
            if None in typ or 'A' in typ[:2]:continue
            possible[typ[2:]]|=1<<i
    for q in range(len(small)+1):
        kinds=[['AB','AC','BC' if i==q else 'BCD'] for i in range(len(small))]
        for case in product(*kinds):
            value=0
            for letters,z in possible.items():
                if all(s in group for s,group in zip(letters,case)):
                    value|=z
            yield (q,*case),value

def generate():
    data=json.loads((OUT/'wheels.json').read_text())
    checks={False:set(),True:set()}
    A=[1,2,3,4]
    for k in range(1,5):
        byrot={tuple(map(tuple,d['rot'])):d for d in data[k-1]['systems']}
        cnt=0
        for share in combinations(A,k):
            names=share+tuple(range(6,10-k))
            for tail in permutations(names[1:]):
                B=[names[0],*tail]
                for key,regions in complete(A,B):
                    d=byrot.pop(key)
                    # Two occurrences of the least vertex need not be
                    # distinguished the same way by the two face walkers.
                    def cycle(r):
                        return min(r[i:]+r[:i] for i in range(len(r)))
                    check(B==d['second'] and sorted(map(cycle,regions))==sorted(map(cycle,d['regions'])))
                    *small,H=d['regions']
                    get=dict(between(A,B,small,H))
                    check(get=={tuple(t[:-3]):t[-3] for t in d['tests']})
                    for test,mask in get.items():
                        checks[test[0]==len(small)].add(mask)
                        cnt+=1
        check(not byrot)
        print('overlap',k,'verified cases',cnt)
    return checks

def typetest(planar):
    X=states(6)
    conditions=['x != 0']
    for i,w in enumerate(X):
        for color in (1,2,3):
            W=tuple(j for j,c in enumerate(w) if c!=color)
            ways=set()
            if planar:
                pairings=matchings(W)
            else:
                pairings=[list(zip(p[::2],p[1::2])) for p in permutations(W)]
            for M in pairings:
                indices=set()
                for ab in M:
                    v=canonical([x^color if j in ab else x for j,x in enumerate(w)])
                    if v!=w:indices.add(X.index(v))
                ways.add(sum(1<<j for j in indices))
            if 0 in ways:continue
            conditions.append(f'(((x &&& {1<<i}) == 0) || '+
                expression([hasall('x',m) for m in sorted(ways)],'||')+')')
    if planar:
        for ds,Q in cells(6):
            mask=sum(1<<i for i,v in enumerate(map(vertex,X))
                if all(v[a]!=v[b] for a,b in ds) and all(len({v[a] for a in q})<=3 for q in Q))
            conditions.append(hit('x',mask))
    return expression(conditions)

if __name__=='__main__':
    projections=generate()
    out=['''import Std.Tactic.BVDecide
/- Generated by src/lean_wheels.py. Bit positions as in Disk.lean. -/
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
namespace Wheels
''']
    for special in [False,True]:
        ids=sorted(projections[special])
        name='special' if special else 'plain'
        print(name,len(ids),'distinct projections')
        out.append(f'def {name} (x : BitVec 31) : Bool :=\n    '+typetest(not special))
        out.append(f'def {name}Tests (x : BitVec 31) : Bool :=\n    '+
            expression([hit('x',m) for m in ids]))
        out.append(f'''
theorem {name}Case (x : BitVec 31) (hx : {name} x = true) :
    {name}Tests x = true := by
  unfold {name} at hx
  unfold {name}Tests
  bv_decide
#print axioms {name}Case
''')
    out.append('end Wheels\n')
    (ROOT/'lean'/'Wheels.lean').write_text('\n'.join(out),encoding='utf-8')
