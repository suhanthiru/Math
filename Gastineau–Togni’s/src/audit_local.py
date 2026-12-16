"""Independent proof-table checker. Python standard library only.

Read the second (Rust) enumeration. Expand the printed representatives by
translations and reflections of each polygon and interchange of equal
polygons. Compare exact sets. Verify the graph-to-graph isomorphisms and
all witnesses, computing distances by Floyd-Warshall on the actual graph.
"""
import json
from itertools import combinations,product
from pathlib import Path
from collections import defaultdict

def edge(a,b):
    assert a!=b
    return (a,b) if a<b else (b,a)

def polygon(n,start=0):
    return [edge(a,a+1) for a in range(start,start+n-1)]+[(start,start+n-1)]

def skeleton(n,m,w):
    assert len(w)==n and w[0]=='0'
    links=[(i,n+int(j,11)) for i,j in enumerate(w) if j!='-']
    assert len({v for u,v in links})==len(links)
    return polygon(n)+polygon(m,n)+links

def expand(es,x):
    rest=[e for e in es if x not in e]
    a=1+max(max(e) for e in es)
    ns=sorted(sum(e)-x for e in es if x in e)
    assert len(ns)==3
    return sorted(rest+[edge(x,a),edge(x,a+1),edge(a,a+1)]+[edge(u,v) for u,v in zip([x,a,a+1],ns)])

P=skeleton(5,5,'02413')
T=expand(P,0)

def orbit(n,m,w):
    links=[(i,int(j,11)) for i,j in enumerate(w) if j!='-']
    for u,v in links:
        for s,t in product([-1,1],repeat=2):
            translated=[(s*(i-u)%n,t*(j-v)%m) for i,j in links]
            for flip in range(2 if n==m else 1):
                out=['-']*n
                for x,y in translated:
                    if flip:
                        x,y=y,x
                    out[x]='0123456789a'[y]
                yield n,m,''.join(out)

def ports(size,es):
    d=[0]*size
    assert len(set(es))==len(es)
    for a,b in es:
        assert 0<=a<b<size
        d[a]+=1
        d[b]+=1
    assert set(d)<={2,3}
    return [i for i in range(size) if d[i]==2]

def diameter(edges):
    """Ordinary graph diameter on the vertices incident to these edges."""
    adj=defaultdict(set)
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    maximum=0
    for x in adj:
        reached=layer={x}
        dist=0
        while len(reached)<len(adj):
            layer={v for u in layer for v in adj[u]}-reached
            assert layer
            reached=reached|layer
            dist+=1
        maximum=max(maximum,dist)
    return maximum

def line_diameter(es):
    assert all(any(d!=e and set(d)&set(e) for d in es) for e in es)
    return diameter([(i,j) for i,j in combinations(range(len(es)),2) if set(es[i])&set(es[j])])

def verify(size,es,colors,mode):
    rem=ports(size,es)
    assert len(es)==len(colors) and set(colors)<=set('0123')
    if mode in ('P','T'):
        raise ValueError('wrong verifier')
    if mode=='ordinary':
        assert '3' not in colors
    if mode=='expand':
        assert not rem and colors.count('3')==2
    if mode=='reduce':
        assert len(rem)==2 and colors.count('3')==1
    assert colors.count('3')<=2
    d=[[0 if i==j else 1000 for j in range(size)] for i in range(size)]
    for i,j in es:
        d[i][j]=d[j][i]=1
    for k in range(size):
        for a in range(size):
            for b in range(size):
                d[a][b]=min(d[a][b],d[a][k]+d[k][b])
    for (a,x),(b,y) in combinations(zip(es,colors),2):
        if x==y:
            assert min(d[i][j] for i in a for j in b)>=(3 if x=='3' else 1)
    for j,v in enumerate(rem):
        forbid=str(j) if mode=='reduce' else '0'
        assert all(v not in e or c!=forbid for e,c in zip(es,colors))
        if mode=='reduce':
            assert all(d[v][a]>=2 and d[v][b]>=2 for (a,b),c in zip(es,colors) if c=='3')

def chords(n,free):
    if not free:
        yield ()
        return
    i,*others=free
    yield from chords(n,others)
    for j in others:
        if (i<n)==(j<n):
            for rest in chords(n,[u for u in others if u!=j]):
                yield ((i,j),)+rest

def main():
    data=json.loads(Path("proofs/local.json").read_text())
    assert diameter(P)==2 and line_diameter(P)==line_diameter(T)==3
    assert len(data['expand'])==12
    for x,t in enumerate(data['expand']):
        es=expand(T,x)
        verify(14,es,t,'expand')
        assert line_diameter(es)==4
    assert diameter(expand(T,1))==3
    print('Line diameters: P and T, 3. All 12 expansions of T, 4.')
    rows=defaultdict(dict)
    for row in data['pairs']:
        n,m,w=[row[k] for k in ('n','m','word')]
        cs=tuple(tuple(e) for e in row['chords'])
        assert cs not in rows[n,m,w]
        rows[n,m,w][cs]=row
    printed=set()
    checks=0
    for (n,m,w),variants in rows.items():
        eq=set(orbit(n,m,w))
        assert all(r['orbit']==len(eq) for r in variants.values())
        assert not (printed & eq)
        printed.update(eq)
        base=skeleton(n,m,w)
        possible=set(chords(n,ports(n+m,base)))
        assert set(variants)<=possible
        for cs in possible:
            es=base+list(cs)
            if cs not in variants:
                # In the all-ordinary rows identify any two same-color
                # dangling edges by joining their ends with color zero.
                r=variants[()]
                assert r['action']=='ordinary'
                verify(n+m,es,r['cert']+'0'*len(cs),'ordinary')
            else:
                r=variants[cs]
                tag=r['action']
                c=r['cert']
                if tag in ('P','T'):
                    assert sorted(c)==list(range(n+m))
                    assert sorted(edge(c[a],c[b]) for a,b in es)==sorted(P if tag=='P' else T)
                else:
                    assert tag in ('ordinary','pack','reduce')
                    verify(n+m,es,c,tag)
            checks+=1
    file=Path('proofs/words.txt').read_text().splitlines()
    actual={(int(a),int(b),w) for a,b,w in (r.split() for r in file)}
    assert len(actual)==len(file) and actual==printed
    print('Dense words:',len(printed),'orbits:',len(rows),'chord variants:',checks)
    print('All witnesses, permutations, boundary colors, port buffers and 12 expansions verified.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
