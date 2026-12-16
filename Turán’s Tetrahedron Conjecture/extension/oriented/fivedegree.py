"""Elementary five-vertex inequality for the uncoloured problem."""
from collections import defaultdict
from itertools import combinations
from fractions import Fraction
if not __debug__:raise RuntimeError('Run with assertions')
def check():
    V=range(5)
    edges=list(combinations(V,2))
    stats=defaultdict(list)
    for mask in range(1<<10):
        G=[set() for i in V]
        for bit,(i,j) in enumerate(edges):
            if mask>>bit&1:
                G[i].add(j);G[j].add(i)
        d=list(map(len,G))
        if min(d)==0:continue
        e=sum(d)//2
        u=sum(3*len(G[x]&G[y])-d[x]*d[y] for x,y in edges if y not in G[x])
        v=sum((-1)**(d[x]+d[y]) for x,y in edges if y in G[x])
        stats[e].append(23*e-2*u-7*v)
    print('edges, labelled assignments, minimum',[(e,len(T),min(T)) for e,T in sorted(stats.items())])
    assert min(map(min,stats.values()))==88
    assert Fraction(71,115)==1-Fraction(88,230)<Fraction(5,8)
if __name__=='__main__': check()
