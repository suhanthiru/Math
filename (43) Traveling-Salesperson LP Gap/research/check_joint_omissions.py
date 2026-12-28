"""Finite integer checks for joint-omissions.md."""
from itertools import combinations, permutations, product
from random import Random


def pairs(S):
    if not S:
        yield ()
    else:
        for j in range(1,len(S)):
            for M in pairs(S[1:j]+S[j+1:]):
                yield ((S[0],S[j]),)+M


def comp(n,edges):
    labels=list(range(n))
    for u,v in edges:
        a,b=labels[u],labels[v]
        if a!=b:
            labels=[a if x==b else x for x in labels]
    return labels


def scan(edges,forced,n):
    m=len(edges)
    results=[]
    for mask in range(1<<m):
        count=len(set(comp(n,list(forced)+[e for i,e in enumerate(edges) if not mask>>i&1])))
        results.append(count)
    assert results[0]==1
    rank=[mask.bit_count()+1-k for mask,k in enumerate(results)]
    brute=[mask.bit_count() if k==1 else 0 for mask,k in enumerate(results)]
    for mask in range(1<<m):
        for i in range(m):
            if mask>>i&1:
                brute[mask]=max(brute[mask],brute[mask^(1<<i)])
    assert brute==rank
    rng=Random(36)
    count=0
    for _ in range(60):
        eligible=rng.randrange(1<<m)
        removed=seen=0
        for i in rng.sample(range(m),m):
            if eligible>>i&1:
                seen |= 1<<i
                if results[removed|(1<<i)]==1:
                    removed |= 1<<i
            assert removed.bit_count()==rank[seen]
            count+=1
    return count,rank


def interval(n):
    E=[(i,(i+1)%n) for i in range(n)]
    checks=0
    for r in range(1,n//2+1):
        for S in combinations(range(n),2*r):
            for M in pairs(S):
                total=0
                for start in (0,1):
                    omit={S[i] for i in range(start,len(S),2)}
                    G=list(M)+[e for i,e in enumerate(E) if i not in omit]
                    c=comp(n,G)
                    assert len(set(c))==len({c[v] for v in S})
                    total+=len(set(c))
                assert total<=r+1
                checks+=1
    return checks


if __name__=='__main__':
    assert __debug__, 'Use without -O'
    count=0
    for n in range(3,9):
        E=[(i,(i+1)%n) for i in range(n)]
        for M in pairs(tuple(range(n-n%2))):
            c,_=scan(E,M,n)
            count+=c
    G=[(i+4*j,(i+1)%4+4*j) for j in range(2) for i in range(4)]
    for Q in permutations(range(4)):
        c,rank=scan(G,[(i,4+v) for i,v in enumerate(Q)],8)
        count+=c
        if Q==tuple(range(4)):
            assert rank[5]==rank[80]==2
            assert rank[85]==3 and rank[165]==4
    print("Greedy prefix checks",count)
    print("Paired intervals",sum(interval(n) for n in range(3,11)))
