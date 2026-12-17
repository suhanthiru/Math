"""Burnside count of partial orientations of K8 by number of undirected holes.
Independent from both catalogue.cpp and auditcat.cpp. Standard library Python.
"""
from itertools import combinations, permutations
from math import factorial, comb
from collections import Counter
def census(n):
    V=tuple(range(n))
    edges=list(combinations(V,2))
    size=len(edges)
    ways=Counter()
    # The image of an ordered pair can return with the two ends interchanged.
    # In this case the entire orbit is necessarily left unoriented.
    for p in permutations(V):
        avail=set(edges);types=[]
        while avail:
            i,j=avail.pop()
            u,v=p[i],p[j]
            count=1
            while (u,v)!=(i,j) and (u,v)!=(j,i):
                avail.remove((min(u,v),max(u,v)))
                count+=1
                u,v=p[u],p[v]
            types.append((count,2*(u==i)))
        ways[tuple(sorted(types))]+=1
    total=[0]*(size+1)
    for factors,num in ways.items():
        coef=[1]
        for k,alternatives in factors:
            coef=[a+b for a,b in zip([0]*k+coef,[alternatives*x for x in coef]+[0]*k)]
        for k,v in enumerate(coef): total[k]+=v*num
    assert all(v%factorial(n)==0 for v in total)
    return [v//factorial(n) for v in total]
def check(path,lo,hi,counts):
    from pathlib import Path
    from struct import iter_unpack
    classes=Counter(); mass=Counter()
    with Path(path).open('rb') as f:
        for data in iter(lambda:f.read(12*65536),b''):
            for r,count in iter_unpack('<QI',data):
                k=28-r.bit_count()
                assert lo<=k<=hi
                classes[k]+=1;mass[k]+=count
    for i in range(lo,hi+1):
        assert classes[i]==counts[i] and mass[i]==comb(28,i)*2**(28-i)
    print("counts verified",path)
if __name__=='__main__':
    import sys
    assert census(3)==[2,3,1,1]
    assert sum(census(6))==21480 and sum(census(7))==2142288
    counts=census(8)
    print('holes   orbits   accumulated   labelled')
    for k,c in enumerate(counts):
        print(k,c,sum(counts[:k+1]),comb(28,k)*2**(28-k))
    if len(sys.argv)>1:check(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),counts)
