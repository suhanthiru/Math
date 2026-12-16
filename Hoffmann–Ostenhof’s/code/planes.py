"""Test plane reconstruction and parity on synthetic permutation factors.

The families here are selected subsets of factors, not Kempe classes.
All directions, cycle partitions and parity rows are recomputed from
the graph and its four, eight or 32 supplied matching indicators.
"""
from itertools import combinations
from collections import Counter
from functools import reduce
from operator import xor

def check(ok,*context):
    if not ok:raise ValueError(context)

def span(vectors):
    A={0}
    for v in vectors:
        if v not in A:A.update([x^v for x in A])
    return A

def network(tree,dim,pattern):
    # Labels are binary slopes with the root at zero.
    E=[]
    labels=[]
    parts={}
    for a,b in tree:
        ids=[]
        for i in range(8):
            v=len(labels)
            slope=a if i%2==0 else b
            offset=i//2%2
            labels.append((slope,offset))
            parts.setdefault((slope,offset),[]).append(v)
            ids.append(v)
        E.extend(zip(ids,ids[1:]+ids[:1]))
    mid=[]
    for (h,o),ids in parts.items():
        for i in range(1,len(ids),2):
            u,v=ids[i],ids[(i+1)%len(ids)]
            if h==0 and (i==1 or pattern==2):
                s,t=len(labels),len(labels)+1
                labels.extend([(h,o),(h,o)])
                E.extend([(u,s),(s,t),(t,v)])
                mid.append((o,s,t))
            else:E.append((u,v))
    H=[[p for b,s,t in mid if b==o for p in (s,t)] for o in (0,1)]
    if pattern==1:H[0].reverse()
    if pattern==2:H[1]=H[1][1:]+H[1][:1]
    E.extend(zip(*H,strict=True))
    check(len(E)==len({tuple(sorted(e)) for e in E}))
    words=[]
    for v in range(1<<dim):
        c=[((v&h).bit_count()&1)^b for h,b in labels]
        words.append(sum(1<<i for i,(u,w) in enumerate(E) if c[u]!=c[w]))
    check(len(set(words))==len(words))
    return labels,E,words

def circles(E,vertices,m):
    adj=[[] for _ in vertices]
    for i,(u,v) in enumerate(E):
        check(u!=v)
        adj[u].append((v,i));adj[v].append((u,i))
    check(all(len(A)==3 and sum(m>>i&1 for _,i in A)==1 for A in adj))
    part=[-1]*len(vertices)
    sizes=[]
    for u in range(len(part)):
        if part[u]!=-1:continue
        todo=[u];part[u]=len(sizes)
        for v in todo:
            for w,i in adj[v]:
                if not m>>i&1 and part[w]<0:
                    part[w]=part[v];todo.append(w)
        sizes.append(len(todo))
    check(len(sizes)==2 and sizes[0]==sizes[1] and sizes[0]%2==0)
    check(all((part[u]!=part[v])==(m>>i&1) for i,(u,v) in enumerate(E)))
    return tuple(sum(1<<i for i,(v,w) in enumerate(E) if part[v]==b==part[w]) for b in (0,1))

def tables(E,words,F):
    M=[];T=[]
    for i in range(len(E)):
        m=t=0
        for w,(a,b) in zip(words,F,strict=True):
            if w>>i&1:m^=w
            elif a>>i&1:t^=b
            else:t^=a
        M.append(m);T.append(t)
    return M,T

def recover(vertices,E,T):
    # Only incidence and T may be used for this computation.
    adj=[[] for _ in vertices]
    for (u,v),r in zip(E,T,strict=True):
        adj[u].append((v,r));adj[v].append((u,r))
    rows=[]
    for r in set(T)-{0}:
        centers={i for i,A in enumerate(adj) if sorted(x for _,x in A)==[0,r,r]}
        if all(v in centers for i in centers for v,x in adj[i] if not x):rows.append(r)
    return span(rows)

def planes(tree,pattern,stats):
    V,E,W=network(tree,3,pattern)
    F=[circles(E,V,m) for m in W]
    M,T=tables(E,W,F)
    check(not any(M) and not any(T))
    stats['three_spaces']+=1
    for I in combinations(range(8),4):
        if reduce(xor,I):continue
        P,H=tables(E,[W[i] for i in I],[F[i] for i in I])
        check(len(span(P))==4 and len(span(H))==16)
        check(len(span([x^y for x,y in zip(P,H,strict=True)]))==16)
        expected={W[I[0]]^W[j] for j in I}
        check(recover(V,E,H)==expected)
        stats['planes']+=1

def symmetry(tree,pattern=0):
    V,E,W=network(tree,5,pattern)
    F=[circles(E,V,m) for m in W]
    M,T=tables(E,W,F)
    check(not any(M) and not any(T))
    # Basis for (transversal, membership) rows, indexed by sets of size <= 2.
    m=[sum(1<<j for j,w in enumerate(W) if w>>i&1) for i in range(len(E))]
    C=[[sum(1<<j for j,s in enumerate(F) if s[b]>>i&1) for i in range(len(E))] for b in [0,1]]
    B={}
    def add(x):
        while x:
            k=x.bit_length()
            if k not in B:B[k]=x;return
            x^=B[k]
    add((1<<32)-1)
    for y in m:add(y)
    for i,j in combinations(range(len(E)),2):
        t=(C[0][i]&C[1][j])^(C[0][j]&C[1][i])
        add((t<<32)|(m[i]&m[j]))
    return all((((x>>32)&y)^((y>>32)&x)).bit_count()%2==0 for x,y in combinations(B.values(),2))

def main():
    stats=Counter()
    for k in range(3,8):
        for H in combinations(range(1,8),k):
            if len(span(H))==8:
                for pattern in range(3):planes([(0,h) for h in H],pattern,stats)
    print(sorted(stats.items()),flush=True)
    families=[
        ('star',[(0,i) for i in (1,2,4,8,16)],True),
        ('double star',[(0,1),(0,2),(0,4),(1,9),(1,17)],True),
        ('dependent leaves',[(0,i) for i in range(1,12)]+[(0,16)],True),
        ('three arms',[(0,1),(0,2),(0,3),(1,5),(2,10),(3,19)],True),
        ('path',[(0,1),(1,3),(3,7),(7,15),(15,31)],False),
        ('unbalanced',[(0,1),(0,2),(0,4),(0,8),(1,17)],False)]
    for name,E,expected in families:
        observed=[symmetry(E,i) for i in range(3)]
        print(name,observed,flush=True)
        check(observed==[expected]*3,name)

if __name__=='__main__':main()
