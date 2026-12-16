"""Generate trial competitors for the outside-agent exchange in triangle.md.
This file is a search heuristic. Final proof clauses always identify actual allocations.
"""
from pathlib import Path
from itertools import permutations
import json
from verify import N,cases,items,state

def subsets(mask):
    z=mask
    while z:
        yield z
        z=(z-1)&mask

def word(y,m):
    return ''.join(next((str(i) for i in N if y[i] & (1<<k)),'4') for k in range(10))+(format(m,'x') if m else '')

def seeds(code,full=False):
    x,_=state(code,4,7)
    s,a,b,p=N
    f=512
    r=[0]+[sum(items[x[i]][:int(code[6+i])]) for i in [a,b]]
    claim=[f+z for z in r]
    q=[x[i]-r[i] for i in [s,a,b]]
    out={}
    def add(y,*sacrifice):
        if y==x or not all(y):return
        assert all(0<z<1024 for z in y)
        assert all(not y[i]&y[j] for i in N for j in range(i))
        project=sum(1<<i for i in N if y[i]!=x[i] and i not in sacrifice)
        old=out.get(tuple(y))
        if old is None or old.bit_count()>project.bit_count():out[tuple(y)]=project

    add([claim[b],x[a],x[s],x[p]],s)
    add([x[a],claim[b],x[s],x[p]],s)
    add([claim[a],x[b],x[s],x[p]],a)
    add([x[s],claim[b],x[a],x[p]],b)
    for z in subsets(q[a]+x[b]):
        add([claim[a],z,x[s],x[p]],a)
    for z in subsets(q[b]+x[a]):
        add([z,claim[b],x[s],x[p]],s)
    for z in subsets(x[a]+q[b]):
        add([x[s],claim[b],z,x[p]],b)
    # Replace the later source by its claim, shift a path from the other
    # source and use a preferred portion of its bundle with a released item.
    possible={a:[(b,),(b,s),(b,s,a)],b:[(a,),(a,b),(a,b,s)]}
    for i,j in [(a,b),(b,a)]:
        z=x.copy();z[i]=claim[i]
        paths=possible[i]
        paths=paths+[path+(p,) for path in paths]
        if full:paths=[(j,)+path for n in range(4) for path in permutations([u for u in N if u!=j],n)]
        for path in paths:
            start=z.copy()
            for l,t in zip(path,path[1:]):start[l]=z[t]
            for h in items[q[i]]:
                for t in list(subsets(x[j]))+[0]:
                    y=start.copy();y[path[-1]]=t+h
                    add(y,i)
    # Assign pieces of the mixed parcel to a potential blocker.
    mixed=q[a]+r[b]
    for t in subsets(mixed):
        if t==mixed:continue
        left=mixed-t
        for g in items[x[p]]:
            for h in items[left]:
                add([claim[a],g+h,x[s],t])
                add([claim[a],g+h,t,x[s]])
        for u in subsets(left+q[b]+x[s]):
            if u.bit_count()<=2:
                add([claim[a],u,t,x[p]],a)
    return [word(y,m) for y,m in out.items()]

if __name__=='__main__':
    dest=Path('guides');dest.mkdir(exist_ok=True)
    for key in sorted(cases):
        if key[1]=='1' and key[6]=='0' and key[7]!='0' and key[8] not in '0x' and key[9]=='x':
            m=seeds(key)
            (dest/(key+'.trial')).write_text(json.dumps({'menu':m}))
            print(key,len(m))
