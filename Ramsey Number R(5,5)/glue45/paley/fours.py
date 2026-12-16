"""Paley graph P17 and an independent set of four in a (4,5)-graph.
The search uses all maximal triangle-free contact sets without a group quotient.
"""
from itertools import combinations
from collections import Counter
from pathlib import Path
def masks(t):
    while t:
        a=t&-t
        yield a.bit_length()-1
        t^=a

def check(n,g):
    mask=(1<<n)-1
    inv=[mask^x^(1<<i) for i,x in enumerate(g)]
    def table(adj,k):
        tab=bytearray(1<<n)
        for p in combinations(range(n),k):
            if all(adj[i]>>j&1 for i,j in combinations(p,2)):
                tab[sum(1<<v for v in p)]=1
        for x in range(1,1<<n):
            if tab[x]:continue
            if x.bit_count()>k:
                for b in masks(x):
                    if tab[x^(1<<b)]:tab[x]=1;break
        return tab
    t=table(g,3);d=table(inv,3);r=table(inv,2)
    maximal=[x for x in range(1<<n) if not t[x] and all(t[x|(1<<i)] for i in masks(mask^x))]
    # The same maximal set twice is possible in principle for a general graph.
    # Include the diagonal when its complement has no independent triple.
    avail=[sum(1<<j for j,y in enumerate(maximal) if j>=i and not d[mask^(x|y)]) for i,x in enumerate(maximal)]
    print('maximal contacts',Counter(x.bit_count() for x in maximal),'diagonals',sum(w>>i&1 for i,w in enumerate(avail)),flush=True)
    counts=[0]*5
    valid=Counter()
    maximal_union=0
    sample=None
    for i,a in enumerate(maximal):
        counts[0]+=1
        for j in masks(avail[i]):
            b=maximal[j];counts[1]+=1
            pairs=avail[i]&avail[j]
            for k in masks(pairs):
                c=maximal[k];counts[2]+=1
                if r[mask^(a|b|c)]:continue
                counts[3]+=1
                for l in masks(pairs&avail[k]):
                    v=maximal[l]
                    if any(r[mask^(x|y|v)] for x,y in [(a,b),(a,c),(b,c)]):continue
                    counts[4]+=1
                    cover=(a|b|c|v).bit_count()
                    valid[cover]+=1
                    if cover>maximal_union:
                        maximal_union=cover
                        sample=(a,b,c,v)
    print('counts',counts,'union sizes',valid,'witness',sample,flush=True)
    return valid[n]
def paley():
    residues={i*i%17 for i in range(1,17)}
    return [sum(1<<j for j in range(17) if (j-i)%17 in residues) for i in range(17)]
if __name__=='__main__':
    if check(17,paley()):raise ValueError('unresolved maximal contacts')
    print('VERIFIED no independent four outside P17 in any (4,5)-graph')
