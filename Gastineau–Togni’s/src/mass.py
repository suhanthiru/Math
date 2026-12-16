"""Compare labeled counts with the sum of factorial(n)/|Aut(G)|.

The DP knows only counts of labeled vertices of each residual degree. The
optional --independent pass uses NetworkX for graph6, BLISS for a separate
canonical form and VF2 to count automorphisms by listing all isomorphisms.
"""
from functools import lru_cache
from math import factorial, comb
from pathlib import Path
import argparse

@lru_cache(None)
def simple(n1,n2,n3):
    if not n1+n2+n3:
        return 1
    d=3 if n3 else 2 if n2 else 1
    a,b,c=n1-(d==1),n2-(d==2),n3-(d==3)
    total=0
    for i in range(min(d,a)+1):
        for j in range(min(d-i,b)+1):
            k=d-i-j
            if k<=c:
                total+=comb(a,i)*comb(b,j)*comb(c,k)*simple(a-i+j,b-j+k,c-k)
    return total

@lru_cache(None)
def connected(n):
    # Component containing label 0, all other vertices still have degree 3.
    return simple(0,0,n)-sum(comb(n-1,k-1)*connected(k)*simple(0,0,n-k)
                             for k in range(4,n,2))

@lru_cache(None)
def rooted(n):
    # Label 0 is prescribed to have degree 2.
    return simple(0,1,n-1)-sum(comb(n-1,k-1)*rooted(k)*simple(0,0,n-k)
                               for k in range(5,n,2))

def mass(n,independent):
    words=Path(f'results/c{n}.g6').read_bytes().splitlines()
    aut=list(map(int,Path(f'results/c{n}.aut').read_text().splitlines()))
    assert len(words)==len(aut)
    if independent:
        from igraph._igraph import GraphBase
        import networkx as nx
        forms=set()
        for word,a in zip(words,aut):
            x=nx.from_graph6_bytes(word)
            assert len(x)==n and nx.is_connected(x) and all(d==3 for _,d in x.degree)
            g=GraphBase(n,list(x.edges))
            assert g.count_isomorphisms_vf2(g)==a
            canon=g.permute_vertices(g.canonical_permutation())
            form=bytes([n*u+v for u,v in sorted(canon.get_edgelist())]) if n<=16 else tuple(sorted(canon.get_edgelist()))
            assert form not in forms
            forms.add(form)
    fact=factorial(n)
    assert all(a>0 and fact%a==0 for a in aut)
    m=sum(fact//a for a in aut)
    assert m==connected(n)
    print(n,len(words),m,'OK','VF2+BLISS' if independent else 'arithmetic',flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int,nargs='?',default=18)
    p.add_argument('--independent',action='store_true')
    args=p.parse_args()
    for n in range(4,args.n+1,2):
        mass(n,args.independent)
