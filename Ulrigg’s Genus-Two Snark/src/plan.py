"""Find cheap join trees for Lean. No soundness or coverage depends on this heuristic.
The integers in these Python tables use a different edge numbering from Lean.
"""
from itertools import permutations
from dataclasses import dataclass
from maps import check,edges

@dataclass
class Unit:
    dom:int
    cells:set
    tree:object
    effort:int=0

def combine(a,b):
    mask=a.dom^b.dom
    C=set();k=0
    common=a.dom&b.dom
    lookup={}
    for y in b.cells:
        lookup.setdefault(y&common,[]).append(y)
    for x in a.cells:
        for y in lookup.get(x&common,()):
            k+=1
            C.add(x^y)
    work=a.effort+b.effort+len(a.cells)*len(b.cells)+k*len(C)//3
    return Unit(mask,C,(a.tree,b.tree),work)

def arrange(units,width=100):
    # At a fixed set of vertices the exposed assignments are independent of the order.
    # We keep one cheap tree for each set, then a small beam of the sets.
    q={1<<i:u for i,u in enumerate(units)}
    for i in range(1,len(units)):
        nxt={}
        for m,u in q.items():
            for j,v in enumerate(units):
                if (1<<j)&m or not (u.dom&v.dom):continue
                key=m|(1<<j)
                base=u.effort+v.effort+len(u.cells)*len(v.cells)
                if key in nxt and base>=nxt[key].effort:continue
                if (u.dom^v.dom).bit_count()>24:continue
                z=combine(u,v)
                if key not in nxt or z.effort<nxt[key].effort:nxt[key]=z
        check(nxt)
        q=dict(sorted(nxt.items(),key=lambda t:t[1].effort+len(t[1].cells)**2)[:width])
    return next(iter(q.values()))

def plan(r):
    ids={tuple(e):i for i,e in enumerate(edges(r))}
    units=[]
    for v,row in enumerate(r):
        nums=[3*ids[tuple(sorted((v,u)))] for u in row]
        dom=sum(7<<x for x in nums)
        C={sum(1<<(x+c) for x,c in zip(nums,p)) for p in permutations(range(3))}
        units.append(Unit(dom,C,v))
    rest=[];start=0
    while start<len(r):
        for k in (20,13):
            if start+k>len(r) or k>=len(r):continue
            c=sum(u<start or u>=start+k for row in r[start:start+k] for u in row)
            if c!=(4 if k==20 else 3):continue
            rest.append(arrange(units[start:start+k]))
            start+=k
            break
        else:
            rest.append(units[start]);start+=1
    base=sum(u.effort for u in rest)
    for u in rest:u.effort=0
    z=arrange(rest)
    z.effort+=base
    check(not z.dom and not z.cells)
    return z

def as_lean(t):
    if isinstance(t,int):return f'(.leaf {t})'
    a,b=t
    return f'(.node {as_lean(a)} {as_lean(b)})'

if __name__=='__main__':
    from maps import graph6,OUT,load_map
    import json
    for name in ['P','B','Sn7','even18','G3','G64','G4','G76']:
        if name.startswith('G'):r=load_map(name)[0]
        else:r=graph6(json.loads((OUT/(name+'.odd.json')).read_text())['graph6'])
        p=plan(r)
        print(name,p.effort,as_lean(p.tree)[:68],flush=True)
