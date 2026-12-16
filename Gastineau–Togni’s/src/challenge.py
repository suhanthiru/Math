"""Additional reproducible stress tests for the constructive algorithm.

Includes graphs with orders requiring a long graph6 header, repeated
expansions of Petersen, and underlying graphs with many short cuts.
"""
from collections import Counter
from random import Random
import networkx as nx

from construct import construct, graph6
from verify_construct import validate
from check_unsat import read_graph
from pathlib import Path

rng=Random(171110906)
stats=Counter()
tally=Counter()


def test(g, kind, preset=True, lower=0):
    n=g.order()
    # Random relabeling, with the insertion order fixed for graph6.
    perm = list(range(n))
    rng.shuffle(perm)
    num = dict(zip(g,perm,strict=True))
    h=nx.Graph()
    h.add_nodes_from(range(n))
    h.add_edges_from((num[u],num[v]) for u,v in g.edges())
    es=sorted(tuple(sorted(e)) for e in h.edges())
    raw=nx.to_graph6_bytes(h,header=False).strip().decode('ascii')
    assert graph6(raw)==(n,es)
    ans=construct(n,es,stats=stats)
    assert validate(n,es,ans)>=lower
    tally[kind,'blank']+=1
    if preset:
        order = list(range(len(es)))
        rng.shuffle(order)
        colors=['3']*len(es)
        free=[{0,1,2} for _ in range(n)]
        for i in order:
            u,v=es[i]
            choices=sorted(free[u]&free[v])
            if choices and rng.random()<.92:
                c=rng.choice(choices)
                free[u].remove(c)
                free[v].remove(c)
                colors[i]=str(c)
        initial=''.join(colors)
        ans=construct(n,es,initial,stats)
        assert validate(n,es,ans,initial.count('3'))>=lower
        tally[kind,'partial']+=1


def ordinary():
    for g in nx.graph_atlas_g():
        if len(g) and nx.is_connected(g) and max(dict(g.degree()).values())<=3:
            test(g,'atlas')
    for n,count in [(24,80),(32,60),(50,35),(62,12),(64,12),(86,10),
                    (100,8),(128,6),(256,4),(500,2)]:
        for _ in range(count):
            g=nx.random_regular_graph(3,n,seed=rng)
            while not nx.is_connected(g):
                g=nx.random_regular_graph(3,n,seed=rng)
            test(g,'cubic')
            tree={frozenset(e) for e in nx.bfs_edges(g,0)}
            g.remove_edges_from([e for e in g.edges() if frozenset(e) not in tree and rng.random()<.35])
            test(g,'subcubic')
        print('regular and subcubic',n,count,'each',flush=True)


def expansions():
    g=nx.petersen_graph()
    for i in range(100):
        x=rng.choice(list(g))
        a,b,c=list(g[x])
        y=len(g)
        g.remove_edges_from([(x,b),(x,c)])
        g.add_edges_from([(y,b),(y+1,c),(x,y),(y,y+1),(y+1,x)])
        if i in (1,2,3,5,10,25,50,99):
            test(g,'triangle expansions',lower=2)


def chains():
    for m in (2,3,4,7,15,33):
        g=nx.Graph()
        ports=[]
        # Alternate the two exceptional graphs with one edge removed.
        # Each such block forces an internal blank, since coloring the
        # remainder ordinarily would extend across the removed edge.
        for i in range(m):
            name='petersen' if i%2==0 else 'tietze'
            n,es=read_graph(Path(f'proofs/{name}.g6').read_bytes().strip())
            k=len(g)
            omit=rng.choice(es)
            ports.append((k+omit[0],k+omit[1]))
            g.add_edges_from((k+x,k+y) for x,y in es if (x,y)!=omit)
            assert len(g)==k+n
            if i:
                g.add_edge(ports[i-1][1],ports[i][0])
        test(g,'bridge chains',lower=m)
        g.add_edge(ports[-1][1],ports[0][0])
        test(g,'two-edge cuts',lower=m)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    ordinary()
    expansions()
    chains()
    print('Verified inputs:',sorted(tally.items()),sum(tally.values()))
    print('Moves:',sorted(stats.items()))
