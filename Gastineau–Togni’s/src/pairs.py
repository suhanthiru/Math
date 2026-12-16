"""Enumerate two odd circuits with a partial matching between them.

Use dihedral symmetry for positions. Each slot unmatched is -1. Two selected
cycle edges conflict iff a link joins an end on one to an end or a cycle
neighbor of an end on the other. Adjacent positions never match adjacent
positions, as that four-cycle could be recolored.
"""
from itertools import combinations

def dihedral(n):
    for i in range(n):
        for d in [1,-1]:
            yield tuple((i+d*j)%n for j in range(n))

def positions(n,k):
    for a in combinations(range(n),k):
        if any((i+1)%n not in a and i not in a for i in range(n)):
            continue
        if all(a<=tuple(sorted(p[j] for j in a)) for p in dihedral(n)):
            yield a

def bad(n,m,links):
    # bits for forbidden partner edges indexed by their first vertex
    close=[0]*n
    adj=[0]*n
    for x,y in links:
        adj[x]=(1<<y) | (1<<((y-1)%m))
        close[x]=adj[x] | (1<<((y-2)%m)) | (1<<((y+1)%m))
    full=(1<<m)-1
    return all((adj[i-1]|close[i]|close[(i+1)%n]|adj[(i+2)%n])==full for i in range(n))

def matchings(n,m,k):
    for a in positions(n,k):
        for b in positions(m,k):
            perm=[-1]*n
            symA=[p for p in dihedral(n) if set(a)=={p[i] for i in a}]
            symB=[p for p in dihedral(m) if set(b)=={p[i] for i in b}]
            minima={j for j in b if all(j<=p[j] for p in symB)}
            def search(i,rem):
                if i==k:
                    ls=tuple((x,perm[x]) for x in a)
                    if not bad(n,m,ls):
                        return
                    if any(ls>tuple(sorted((p[x],q[y]) for x,y in ls)) for p in symA for q in symB):
                        return
                    # Compare slot sets first. For transposition the already
                    # normalized sets exchange places, so compare link lists
                    # only if the slot sets are equal and remain fixed.
                    if n==m and (a>b or (a==b and any(ls>tuple(sorted((p[y],q[x]) for x,y in ls)) for p in symB for q in symA))):
                        return
                    yield ls
                    return
                x=a[i]
                for y in rem:
                    if not i and y not in minima:
                        continue
                    if any(z!=-1 and (z-y)%m in (1,m-1) for z in [perm[x-1],perm[(x+1)%n]]):
                        continue
                    perm[x]=y
                    yield from search(i+1,rem-{y})
                    perm[x]=-1
            yield from search(0,set(b))

if __name__=='__main__':
    for m in range(5,12,2):
        for n in range(5,m+1,2):
            for k in range((m+1)//2,n+1):
                if m>=9 and k<n:
                    continue
                if n*m>12*k: # each link forbids at most 12 pairs
                    continue
                examples=list(matchings(n,m,k))
                if examples:
                    print(n,m,k,len(examples),flush=True)
                    for links in examples[:20]:
                        print(' ',links,flush=True)
