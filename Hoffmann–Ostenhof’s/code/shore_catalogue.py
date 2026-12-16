"""Separate coverage check from the order 8 through 16 simple catalogues.

Complete a five-port shore by joining two nonadjacent terminals and
joining the other three to a new vertex. Delete a vertex and one other
edge of each listed graph to invert this. Used only as an audit.
"""
from itertools import combinations
from pathlib import Path
import gzip,json
from flows import graph6
from small_shores import code,need

def forests_after_triples(n,A):
    # A mask is good when it induces a forest. Build just the masks
    # with three omitted vertices, and peel vertices of degree <= 1.
    left=(1<<n)-1
    good=set()
    for u,v,w in combinations(range(n),3):
        r=left^(1<<u)^(1<<v)^(1<<w)
        prev=-1
        while prev!=r:
            prev=r
            for i in range(n):
                if r>>i&1 and (r&A[i]).bit_count()<=1:r^=1<<i
        if not r:good.add((u,v,w))
    return any(all(t in good for t in combinations(S,3))for S in combinations(range(n),4))

def boundary_check(n,A):
    # Only connected subsets of order at least 3 can witness failure,
    # since a union of smaller components has boundary at least 6.
    # Enumerate by adjoining one new neighbor in each round.
    small=set(1<<i for i in range(n))
    for k in range(2,n+1):
        larger=set()
        for r in small:
            out=0
            for i in range(n):
                if r>>i&1:out|=A[i]
            out&=~r
            while out:
                b=out&-out;out^=b;larger.add(r|b)
        small=larger
        if k>=3 and any(sum(3-(r&A[i]).bit_count() for i in range(n) if r>>i&1)<5
                        for r in larger):return False
    return True

def enumerate_shores(n):
    seen=set()
    with gzip.open(f'data/tables/cub{n+1:02d}.g6.tsv.gz','rt')as f:
        for line in f:
            N,E=graph6(line.split()[0])
            need(N==n+1)
            A=[0]*N
            for i,j in E:A[i]|=1<<j;A[j]|=1<<i
            # All short circuits must be hit by the removed vertex
            # or removed edge. Use bitwise masks to filter pairs.
            cuts=[(1<<len(E))-1 for _ in range(N)]
            for j,(a,b) in enumerate(E):
                for u in (a,b):cuts[u]&=~(1<<j)
            ids={tuple(sorted(e)):1<<i for i,e in enumerate(E)}
            adj=[sorted(x for x in range(N)if m>>x&1)for m in A]
            for u in range(N):
                for x,y in combinations(adj[u],2):
                    if u>min(x,y):continue
                    steps=[u,x,y]
                    cyc=[]
                    if y in adj[x]:cyc.append(steps)
                    for v in adj[x]:
                        if v>u and y in adj[v]:cyc.append(steps+[v])
                    for vertices in cyc:
                        mask=sum(e for (v,w),e in ids.items()if v in vertices and w in vertices)
                        for z in range(N):
                            if z not in vertices:cuts[z]&=mask
            for v in range(N):
                if not cuts[v]:continue
                possible=cuts[v]
                for x in adj[v]:
                    for y in adj[x]:possible&=~ids[tuple(sorted((x,y)))]
                if not possible:continue
                def compress(m):return (m&((1<<v)-1))|((m>>(v+1))<<v)
                V=A.copy()
                for k,(a,b) in enumerate(E):
                    if not possible>>k&1:continue
                    V[a]^=1<<b;V[b]^=1<<a
                    T=tuple(compress(m)for i,m in enumerate(V) if i!=v)
                    V[a]^=1<<b;V[b]^=1<<a
                    if any((T[i]&T[j]).bit_count()>=(1 if T[i]>>j&1 else 2)
                        for i in range(n)for j in range(i)):continue
                    seen.add(code(T))
    return seen

def main():
    with gzip.open('certificates/small_shores.json.gz')as f:cert=json.load(f)
    for results,rows in cert['orders']:
        n=results[0]
        seen=enumerate_shores(n)
        keep=set()
        for E in seen:
            A=[0]*n
            for x,y in E:A[x]|=1<<y;A[y]|=1<<x
            if forests_after_triples(n,A) and boundary_check(n,A):keep.add(E)
        target={tuple(map(tuple,row[0]))for row in rows}
        need(keep==target,n,len(keep),len(target),next(iter(keep-target),None),next(iter(target-keep),None))
        print('Catalogue audit',n,'candidates',len(seen),'matching shores',len(keep),flush=True)
if __name__=='__main__':main()
