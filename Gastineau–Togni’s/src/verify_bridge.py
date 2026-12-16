"""Read each Rust certificate independently. This checker needs only Python.

Rebuild one-root sides with a second implementation from the descriptions
in the paper. Each color list is checked by matching incidences and the
existence or absence of one- and two-step walks between endpoints.
"""
from pathlib import Path
from functools import cache
from collections import Counter
from lower import lower
import sys

@cache
def regular(m):
    graphs=[]
    for line in Path(f'results/c{m}.g6').read_bytes().splitlines():
        assert line[0]==63+m and 1+((m*(m-1)//2+5)//6)==len(line)
        stream=''.join(format(x-63,'06b') for x in line[1:])
        e=[]
        for b in range(m):
            for a in range(b):
                if stream[b*(b-1)//2+a]=='1':
                    e.append((a,b))
        assert len(e)*2==3*m
        graphs.append(e)
    return graphs

def sides(n):
    if n<5:
        return
    for es in regular(n-1):
        e=sorted((a+1,b+1) for a,b in es)
        for i,(a,b) in enumerate(e):
            yield [(0,a),(0,b)] + e[:i]+e[i+1:]
    for e in sides(n-2):
        (z,a),(w,b)=e[:2]
        assert z==0 and w==0 and a<b
        yield [(0,n-2),(0,n-1)] + sorted(e[2:]+[(a,n-1),(b,n-2),(n-2,n-1)])
    for e in sides(n-4):
        yield [(0,1),(0,2),(1,2),(1,3),(2,3),(3,4)] + [(u+4,v+4) for u,v in e]

def verify(n,e,buf):
    nb=[0]*n
    colors=[0]*n
    red=[]
    for i,(u,v) in enumerate(e):
        assert 0<=u<v<n and nb[u]>>v&1==0
        nb[u]|=1<<v
        nb[v]|=1<<u
        c=(buf[i//4]>>(2*(i%4)))&3
        bit=1<<c
        assert (colors[u]|colors[v])&bit==0
        colors[u]|=bit
        colors[v]|=bit
        if c==3:
            red.append((u,v))
    assert nb[0].bit_count()==2 and all(z.bit_count()==3 for z in nb[1:])
    for i,(u,v) in enumerate(red):
        # No special endpoint is at distance 0 or 1 from the root.
        assert (u!=0 and v!=0 and ((nb[u]|nb[v])&1)==0)
        for a,b in red[:i]:
            # Disjointness follows already from the matching check.
            assert not ((nb[u]|nb[v]) & ((1<<a)|(1<<b))) # distance 1
            assert not ((nb[u]|nb[v]) & (nb[a]|nb[b])) # distance 2
    return len(red)

def check(n):
    size=((3*n-1)//2+3)//4
    hist=Counter()
    leaves=0
    with Path(f'results/h{n}.col').open('rb') as f:
        for e in sides(n):
            buf=f.read(size)
            assert len(buf)==size
            r=verify(n,e,buf)
            leaves+=lower(n,e,r)
            hist[r]+=1
        assert not f.read(1)
    print(n, sum(hist.values()), sorted(hist.items()), "all minima, root distances >=2,",
          leaves,"near-perfect matchings tested",flush=True)
    return sum(hist.values())

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    bound=int(sys.argv[1]) if len(sys.argv)>1 else 19
    counts={n:check(n) for n in range(5,bound+1,2)}
    print('verified',sum(counts.values()),'occurrences')
    for i in range(5,13,2):
        print('order-24 split',i,24-i,counts[i]*counts[24-i],'ordered half-occurrence pairs')
