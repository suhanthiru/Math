"""Exhaustive local calculation for two dense circuits.

Use n<=m, link position zero to position zero by rotation. A word has one
slot per position of the n-cycle, with -1 for an unlinked position. Avoid
adjacent-to-adjacent links and prune a prefix as soon as compatible
representatives are known to exist. No solver is involved.
"""
from itertools import product
from collections import defaultdict

def conflict(a,b,c,d,m):
    # On the first circuit the selected edge has ends mapped to b,c.
    # a,d are the images of the two outer neighbors. Check every possible
    # partner edge with first index j in the cyclic order.
    return all((b in ((j-1)%m,j,(j+1)%m,(j+2)%m) or
                c in ((j-1)%m,j,(j+1)%m,(j+2)%m) or
                a in (j,(j+1)%m) or d in (j,(j+1)%m)) for j in range(m))

def stuck(n,m):
    p=[0]
    def ok(a,b):
        if a<0 or b<0:
            return a!=b
        return (a-b)%m not in (1,m-1)
    def visit(rem):
        if len(p)==n:
            if not ok(p[-1],0) or any((j+1)%m in rem for j in rem):
                return
            q=p+p[:3]
            if all(conflict(*q[i:i+4],m) for i in range(n-3,n)):
                yield tuple(p)
            return
        for b in [-1]+sorted(rem):
            if not ok(p[-1],b):
                continue
            if len(p)>=3 and not conflict(*p[-3:],b,m):
                continue
            p.append(b)
            yield from visit(rem-{b})
            p.pop()
    yield from visit(set(range(1,m)))

def normalized(p,m):
    # All symmetries fixing a link at 0-0, including interchange for equal
    # lengths. The minimum here is a convenience for the printed table.
    n=len(p)
    for i,z in enumerate(p):
        if z<0:
            continue
        for a,b in product([1,-1],repeat=2):
            q=tuple((b*(p[(i+a*j)%n]-z))%m if p[(i+a*j)%n]>=0 else -1 for j in range(n))
            yield q
            if n==m:
                yield tuple(q.index(j) if j in q else -1 for j in range(m))

def representatives():
    for n in range(5,12,2):
        for m in range(n,12,2):
            orbits=defaultdict(list)
            for p in stuck(n,m):
                orbits[min(normalized(p,m))].append(p)
            for p,ps in sorted(orbits.items()):
                yield n,m,p,ps

def word(p):
    return ''.join('-' if i<0 else '0123456789a'[i] for i in p)

if __name__=='__main__':
    for n,m,p,ps in representatives():
        assert set(ps)==set(normalized(p,m))
        print(n,m,word(p),len(ps),flush=True)
