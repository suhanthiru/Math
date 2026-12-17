"""Find the short certificates printed in the paper. No trust in search needed."""
from itertools import combinations
from pathlib import Path
import json
import networkx as nx
from dense import representatives, word
from exact import solve, edges, verify

def cycle(start,n):
    return [(start+i,start+(i+1)%n) for i in range(n)]

def base(n,m,p):
    return cycle(0,n)+cycle(n,m)+[(i,n+j) for i,j in enumerate(p) if j>=0]

def expand(g,v):
    h=g.copy()
    r=len(g)
    for w,b in zip(sorted(g[v]),[v,r,r+1]):
        h.remove_edge(v,w)
        h.add_edge(b,w)
    nx.add_cycle(h,[v,r,r+1])
    return h

def find(es,stubs,kind):
    g=nx.Graph(es)
    n=len(g)
    assert set(g)==set(range(n))
    for i,v in enumerate(stubs):
        g.add_edge(v,n+i)
    sortedes=edges(g)
    units={i:stubs[e[0]] for i,e in enumerate(sortedes) if e[1]>=n}
    if kind=='reduce':
        avoid=set(stubs).union(*(set(g[x]) for x in stubs))
        sol=solve(g,avoid,units)
    else:
        sol=solve(g,set(g),units)
        if sol is None:
            sol=solve(g,[],units)
    assert sol and sol.count('3')<=2
    if kind=='reduce':
        assert sol.count('3')==1
    verify(g,sol)
    lookup=dict(zip(sortedes,sol))
    return ''.join(lookup[tuple(sorted(e))] for e in es)

def cases():
    petersen=nx.Graph(base(5,5,[0,2,4,1,3]))
    tietze=expand(petersen,0)
    for n,m,p,ps in representatives():
        w=word(p)
        es=base(n,m,p);g=nx.Graph(es)
        ports=sorted(v for v in g if g.degree(v)==2)
        chords=[(x,y) for x,y in combinations(ports,2) if (x<n)==(y<n)]
        # In ordinary rows we keep all potential chords at color zero.
        special=w in ('03715','0-25-14','02513')
        for k in range(1+len(ports)//2 if special else 1):
            for extra in combinations(chords,k):
                endpoints=set(sum(extra,()))
                if len(endpoints)!=2*k:
                    continue
                left=[x for x in ports if x not in endpoints]
                action=('P' if w=='02413' else 'T' if w=='02513' and extra else
                        'reduce' if w in ('0-142','02513') else
                        'pack' if w in ('03715','0-25-14') else 'ordinary')
                ee=es+list(extra)
                if action in ('P','T'):
                    target=petersen if action=='P' else tietze
                    gm=nx.algorithms.isomorphism.GraphMatcher(nx.Graph(ee),target)
                    assert gm.is_isomorphic()
                    cert=[gm.mapping[i] for i in range(n+m)]
                else:
                    stubs={v: (i if action=='reduce' else 0) for i,v in enumerate(left)}
                    cert=find(ee,stubs,action)
                    if action=='ordinary':
                        assert '3' not in cert
                yield dict(n=n,m=m,word=w,orbit=len(ps),chords=extra,action=action,cert=cert)

def expansions():
    p=nx.Graph(base(5,5,[0,2,4,1,3]))
    t=expand(p,0)
    for i in range(12):
        h=expand(t,i)
        c=find(edges(h),{},'expand')
        assert c.count('3')==2
        yield c

if __name__=='__main__':
    data=dict(pairs=list(cases()),expand=list(expansions()))
    Path('proofs/local.json').write_text(json.dumps(data,indent=2)+'\n',encoding='ascii',newline='\n')
    for row in data['pairs']:
        print(*row.values())
    for i,s in enumerate(data['expand']):
        print('expand',i,s)
