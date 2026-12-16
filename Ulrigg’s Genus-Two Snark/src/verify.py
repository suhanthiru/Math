"""Independent witness verification. No imports from the reference checker."""
from pathlib import Path
from itertools import combinations
import json
from collections import Counter

BASE=Path(__file__).resolve().parent.parent
OUT=BASE/'results'


def require(condition, msg="invalid data"):
    if not condition:
        raise AssertionError(msg)


def read(name):
    return json.loads((OUT/name).read_text())


def recover(walks,n):
    # Work backwards from the polygons to the rotation, not from the input adjacency.
    successors=[{} for _ in range(n)]
    face={}
    for i,walk in enumerate(walks):
        require(3<=len(walk)==len(set(walk)))
        for j,x in enumerate(walk):
            y=walk[(j+1)%len(walk)]
            require(0<=x<n and (x,y) not in face)
            face[x,y]=i
            require(walk[j-1] not in successors[x])
            successors[x][walk[j-1]]=y
    links=[]
    for row in successors:
        require(set(row.keys())==set(row.values()) and len(row) in (3,4))
        a=min(row)
        order=[a]
        while row[a]!=order[0]:
            a=row[a]
            require(a not in order)
            order.append(a)
        require(len(order)==len(row))
        links.append(order)
    pairs=Counter()
    edge_set=[]
    for (x,y),i in face.items():
        j=face[y,x]
        require(x!=y and i!=j)
        if x<y:
            pairs[tuple(sorted([i,j]))]+=1
            edge_set.append([x,y])
    seen={0}
    for _ in range(n):
        seen|={v for x in seen for v in links[x]}
    require(len(seen)==n)
    # Every edge must lie in a closed facial cycle. Connectivity + cubicity checked above.
    numerator=2-n+len(edge_set)-len(walks)
    require(numerator>=0 and numerator%2==0)
    poly=True
    for u,v in combinations(range(len(walks)),2):
        common=set(walks[u]).intersection(walks[v])
        if len(common)>1 and (len(common)!=2 or pairs[u,v]!=1):
            poly=False
    return links,sorted(edge_set),numerator//2,max(pairs.values()),poly


def same(a,b):
    return len(a)==len(b) and all(len(x)==len(y) and any(x[i:]+x[:i]==y for i in range(len(x))) for x,y in zip(a,b))


def decode(code):
    n=ord(code[0])-63
    packed=0
    for char in code[1:]:
        packed=(packed<<6)+(ord(char)-63)
    shift=6*(len(code)-1)
    es=[]
    for i in range(n):
        for j in range(i):
            shift-=1
            if (packed>>shift)&1:
                es.append([j,i])
    require(0<=shift<6 and packed%(1<<shift)==0)
    return n,sorted(es)


def enumerate_matchings(n,es):
    # The least available vertex always goes first. Upper endpoints determine the rest.
    forward=[[] for _ in range(n)]
    for a,b in es:
        forward[a].append(b)
    def go(mask):
        if not mask:
            yield ()
            return
        u=(mask & -mask).bit_length()-1
        for v in forward[u]:
            if mask&(1<<v):
                for tail in go(mask-(1<<u)-(1<<v)):
                    yield (v,)+tail
    yield from go((1<<n)-1)


def verify_certificate(obj):
    n,es=decode(obj['graph6'])
    require(all(sum(i in e for e in es)==3 for i in range(n)))
    remaining=set(enumerate_matchings(n,es))
    for matching,odd in obj['matchings']:
        remaining.remove(tuple(matching))
        spare={tuple(e) for e in es}
        unmatched=set(range(n))
        for v in matching:
            u=min(unmatched)
            unmatched.remove(u)
            unmatched.remove(v)
            spare.remove((u,v))
        require(not unmatched)
        require(len(odd)%2 and len(set(odd))==len(odd))
        for a,b in zip(odd,odd[1:]+odd[:1]):
            require(tuple(sorted((a,b))) in spare)
    require(not remaining)
    return len(obj['matchings'])


def count_tait(n,es):
    # Independent direct coloring DP. No reduction by global symmetry.
    incident=[set() for _ in range(n)]
    for j,(u,v) in enumerate(es):
        incident[u].add(j);incident[v].add(j)
    require(all(len(t)==3 for t in incident))
    # Perform variable elimination in a connected order. Keys are the colors on cut edges.
    unseen=set(range(n))
    frontier=set()
    ways={():1}
    while unseen:
        x=max(sorted(unseen),key=lambda i:len(incident[i]&frontier))
        previous=sorted(frontier)
        frontier^=incident[x]
        current=sorted(frontier)
        m=Counter()
        for key,weight in ways.items():
            assignment=dict(zip(previous,key))
            present=[assignment[j] for j in incident[x] if j in assignment]
            if len(set(present))!=len(present):
                continue
            from itertools import permutations
            used=[j for j in incident[x] if j not in assignment]
            for cols in permutations(sorted({1,2,3}-set(present))):
                assignment.update(zip(used,cols))
                m[tuple(assignment[j] for j in current)]+=weight
        ways=m
        unseen.remove(x)
    return ways.get((),0)


def main():
    report=read('controls.json')
    for name in ['Bprime','G3','G4','G64','G76']:
        path=BASE/'data'/'ulrigg'/name
        rot=[[int(v)-1 for v in r.split()] for r in (path/'rotation.txt').read_text().splitlines()[1:]]
        cycles=[]
        for r in (path/'faces.txt').read_text().splitlines():
            a=[int(v)-1 for v in r.split()]
            require(a.pop()==a[0])
            cycles.append(a)
        result=recover(cycles,len(rot))
        links,edges,g,limit,poly=result
        require(same(links,rot))
        known=report[name]
        require(limit==1 and g==known['genus'] and poly==known['poly'])
        if name!='Bprime':
            require(count_tait(len(rot),edges)==0)
        print(name,len(links),len(edges),len(cycles),g,'max shared',limit,'polyhedral',poly)
        if name not in ('G3','G64'):
            continue
        w=read(name+'.json')
        for side in ('arm','core','final'):
            t=w[side]
            r,e,h,d,p=recover(t['faces'],len(t['rotation']))
            require(d==1 and e==t['edges'] and same(t['rotation'],r))
            require(h==t['audit']['genus'] and p==t['audit']['poly'])
            if side=='final':
                require(e==edges and same(links,r))
        verify_cut(w,edges)
        require(sum(1 for _ in enumerate_matchings(len(rot),edges))==known['perfect_matchings'])
    for name in ('B','P','Sn7','even18'):
        obj=read(name+'.odd.json')
        require(verify_certificate(obj)==report[name]['perfect_matchings'])
        require(count_tait(*decode(obj['graph6']))==0)
        print(name,len(obj['matchings']),'matching witnesses verified')
    n,e=decode(read('even18.odd.json')['graph6'])
    cycles=[[int(v) for v in line.split()] for line in (BASE/'data'/'even18.txt').read_text().splitlines()]
    _,es,g,d,p=recover(cycles,n)
    require(es==e and g==2 and d>1 and not p)
    print('parallel-edge control rejected, maximum shared edge count',d)
    require(count_tait(4,list(combinations(range(4),2)))==6)
    print('K4 positive control: six proper labeled edge colorings')


def verify_cut(w,edges):
    # Recover the given boundary links in the final graph after deleting the vertex blocks.
    k=w['k']
    n,y=decode(w['Y'])
    a,s=decode(w['S'])
    m=n-2*k
    phi=w['arm_from_Sn7']
    port=[phi[i] for i in (0,17,1,19)]
    arm_edges={tuple(sorted((phi[x],phi[z]))) for x,z in s if (x,z) not in [(0,1),(17,19)]}
    require(len(arm_edges)==3*a//2-2)
    require(count_tait(n,y)==count_tait(a,s)==0)
    # Label original Y vertices by their eventual block, or by themselves.
    def block(x):
        return x if x<m else m+(x-m)//2
    def end(x,z):
        if x<m:
            return x
        i=block(x)-m
        site=w['core']['rotation'][block(x)]
        return m+i*a+w['attach'][i][site.index(block(z))]
    outside=set()
    for x,z in y:
        if block(x)==block(z):
            require(x>=m and x%2==0 and z==x+1)
        else:
            outside.add(tuple(sorted((end(x,z),end(z,x)))))
    for i in range(k):
        for r in (0,1):
            x=m+2*i+r
            adj={end(x,u+v-x)-m-i*a for u,v in y if x in (u,v) and block(u)!=block(v)}
            require(adj in [set(port[::2]),set(port[1::2])])
        outer=w['arm']['rotation'][-1]
        require(same([w['attach'][i]],[outer[::-1]]))
        for x,z in arm_edges:
            outside.add((m+i*a+x,m+i*a+z))
    require(sorted(outside)==list(map(tuple,edges)))


if __name__=='__main__':
    main()
