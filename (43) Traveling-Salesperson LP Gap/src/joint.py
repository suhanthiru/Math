"""Exhaustive small test for a common marked law. No solver assumptions needed
for a separating inequality once the valid columns have been computed."""
from itertools import combinations
from fractions import Fraction
from collections import Counter

def allcolumns(n,E):
    C=[1<<i for i,(_,_,x) in enumerate(E) if x<1]
    units=sum(1<<i for i,(_,_,x) in enumerate(E) if x==1)
    cuts=[]
    for S in range(1,1<<(n-1)):
        mask=sum(1<<i for i,(a,b,_) in enumerate(E) if (S>>a^S>>b)&1)
        cuts.append(mask)
    for f in range(1<<len(E)):
        if any((f&cuts[(1<<i)-1]).bit_count()%2 for i in range(n-1)):continue
        free=[c for c in C if not c&f]
        must=[w for w in cuts if not w&f and (w&units).bit_count()<2]
        if not must:
            yield tuple((1 if f>>i&1 else 2 if units>>i&1 else 0) for i in range(len(E)))
            continue
        for t in range(1,len(free)+1):
            for extra in combinations(free,t):
                j=sum(extra)
                if not all(w&j for w in must):continue
                if any(all(w&(j^e) for w in must) for e in extra):continue
                yield tuple(1 if f>>i&1 else 2 if (units|j)>>i&1 else 0 for i in range(len(E)))

def case():
    import networkx as nx
    from pathlib import Path
    H=nx.from_graph6_bytes(Path('data/supports/4_8.g6').read_bytes().splitlines()[1])
    E=[(a,b,1 if i in (1,4,7,10) else Fraction(1,2)) for i,(a,b) in enumerate(sorted(H.edges(),key=lambda z:(z[1],z[0])))]
    return 8,E

if __name__=='__main__':
    n,E=case();print(E)
    C=list(allcolumns(n,E))
    rim=[i for i,(_,_,x) in enumerate(E) if x<1]
    values=Counter(sum(row[i] for i in rim) for row in C)
    budget=Fraction(4,3)*sum(E[i][2] for i in rim)
    print(len(C),'minimal columns, rim counts',sorted(values.items()),'budget',budget)
    if len(C)!=113 or min(values)!=6 or min(values)<=budget:
        raise ValueError('joint obstruction')
