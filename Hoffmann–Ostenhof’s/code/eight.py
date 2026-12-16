"""Finite linear-algebra check for a conditioned set of eight two-circuit factors.

Coordinates are indexed by the eight matchings. The sign pattern of a
vertex is stored as a byte. A form on W is recorded by a list of values
of its linear map W -> W*, each dual vector stored as bits on a basis.
"""
from collections import Counter
from itertools import combinations

def require(ok,*args):
    if not ok:raise ValueError(args)

def span(B):
    ans=[0]
    for e in B:ans.extend([x^e for x in ans])
    return ans

def basis(masks,start=()):
    B=list(start)
    seen=set(span(B))
    for s in masks:
        if s not in seen:
            B.append(s)
            seen.update([x^s for x in seen])
    return B

def run(dual):
    W=[s for s in range(256) if not any((s&x).bit_count()%2 for x in dual)]
    B=basis(W,[255])
    W=span(B)
    require(len(W)==1<<(8-len(dual)))
    require(all(x.bit_count()==4 for x in span(dual) if x not in (0,255)))
    n=len(B)
    pair=list(combinations(range(1,n),2))
    # Dual vector of the dot product with any byte, restricted to W.
    q=[sum(((x&b).bit_count()%2)<<i for i,b in enumerate(B)) for x in range(256)]
    stats=Counter()
    for c in range(1<<len(pair)):
        col=[0]*n
        for j,(a,b) in enumerate(pair):
            if c>>j&1:
                col[a]|=1<<b
                col[b]|=1<<a
        L=span(col)  # indexed by coefficient vector, with repetitions
        # No nonconstant vertex could be reached if one of the
        # two anchors had only the two constant signs as neighbors.
        if not any(L[i]==0 for i in range(2,len(W))):continue
        if not any(L[i]==q[W[i]] for i in range(2,len(W))):continue
        # All s,t with L(s+t,r) = dot(s&t,r) on W.
        adj=[[] for s in W]
        for i in range(len(W)):
            a=W[i]
            for j in range(i):
                if L[i^j]==q[a&W[j]]:
                    adj[i].append(j)
                    adj[j].append(i)
        live=set(range(len(W)))
        for bit in range(8):
            for source in (0,1):
                todo=[source]
                seen={source}
                for i in todo:
                    for j in adj[i]:
                        if j not in seen and W[j]>>bit&1==source:
                            seen.add(j)
                            todo.append(j)
                live={i for i in live if i in seen or W[i]>>bit&1!=source}
        k=len(basis(W[i] for i in live))
        stats[k]+=1
        require(k<n,dual,c,live)
    result=(1<<len(pair),sum(stats.values()),max(stats))
    print('dual',dual,'dimension',n,'forms, pass first test, max live dimension',result,
          'histogram',sorted(stats.items()),flush=True)
    return result

def main():
    require(run([255,15,51])==(64,20,4))
    require(run([255,15])==(1024,1024,4))
    require(run([255])==(32768,10752,2))

if __name__=='__main__':main()
