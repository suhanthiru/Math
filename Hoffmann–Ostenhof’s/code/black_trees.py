"""Two induced copies of any subcubic tree as the nontrivial black components.

Python standard library. For each white edge we construct its own Klein
flow. For the black edges the two exact obstructions used below are the
Petersen pole truth table and the absence of a nonempty even subgraph
in a finite tree. Output is in certificates/black_trees.json.gz.
"""
import argparse
from collections import Counter
import gzip
from itertools import product
import json
from pathlib import Path
from flows import analyze,valid
from ladders import P,pins,ladder,require

def table():
    # Independent of the backtracker. The port values at the low vertices
    # are forced by their two incident internal edge values.
    solutions={}
    for hole in [None,*range(10)]:
        states={}
        for labels in product(*[(0,) if i==hole else (1,2,3) for i in range(10)]):
            x=[0]*8
            for (u,v),b in zip(P,labels):x[u]^=b;x[v]^=b
            if any(x[4:]):continue
            ports=tuple(x[v] for v in pins)
            if hole is None or all(ports):states[ports]=labels
        solutions[hole]=states
    F=solutions[None]
    require({x for x in F if all(x)}=={(a,a,b,b) for a,b in product(range(1,4),repeat=2)})
    for j in range(4):
        require({x for x in F if x[j]==0 and x.count(0)==1}==
                {x for x in product(range(4),repeat=4) if x[j]==0 and set(x)==set(range(4))})
    for j in range(10):
        require(all((a,a,b,b) in solutions[j] for a,b in product(range(1,4),repeat=2) if a!=b))
    return solutions

def tree_adj(T):
    n=len(T)+1
    A=[[] for _ in range(n)]
    for j,(u,v) in enumerate(T):
        require(0<=u<n and 0<=v<n and u!=v,'edge',u,v,n)
        A[u].append((v,j));A[v].append((u,j))
    q=[0];seen={0}
    for u in q:
        for v,j in A[u]:
            if v not in seen:q.append(v);seen.add(v)
    require(len(q)==n and max(map(len,A))<=3 and n>=2,'not a nontrivial subcubic tree')
    return A

def key(T):
    A=tree_adj(T)
    def rooted(u,v):
        return '('+''.join(sorted(rooted(w,u) for w,_ in A[u] if w!=v))+')'
    return min(rooted(u,-1) for u in range(len(A)))

def trees(limit):
    last=[[(0,1)]]
    for n in range(2,limit+1):
        more={}
        for T in last:
            yield T
            for v,N in enumerate(tree_adj(T)):
                if len(N)<3:
                    U=T+[(v,n)]
                    more.setdefault(key(U),U)
        last=list(more.values())

def ball(r):
    T=[]
    front=[0]
    for i in range(r):
        more=[]
        for u in front:
            for _ in range(2 if i else 3):
                v=len(T)+1;T.append((u,v));more.append(v)
        front=more
    return T

def color(A,root=0,zero_rung=False,other=None):
    # Fix a path if requested. Else allow just the root of degree two
    # to have two equal values when its rung has been removed.
    prev={root:(None,None)}
    q=[root]
    for v in q:
        for u,j in A[v]:
            if u not in prev:q.append(u);prev[u]=v,j
    path=set();x=[0]*(len(A)-1)
    if other is not None:
        v=other;c=2
        while v!=root:
            v,j=prev[v];x[j]=c;path.add(j);c^=1
    for v in q:
        taken={x[j] for _,j in A[v] if x[j]}
        for u,j in A[v]:
            if not x[j]:
                x[j]=1 if v==root and zero_rung else min({1,2,3}-taken)
                taken.add(x[j])
        require(len(taken)==len(A[v])-(v==root and zero_rung),'degree',v)
    return x,[a^(j in path) for j,a in enumerate(x)]

def graph(T):
    A=tree_adj(T)
    leaves=[u for u,N in enumerate(A) if len(N)==1]
    inner=[u for u,N in enumerate(A) if len(N)>1]
    L=len(leaves);J=len(inner);m=len(T)
    require(J>0)
    tag={v:8*i for i,v in enumerate(leaves)}
    tag.update({v:8*L+2*i for i,v in enumerate(inner)})
    n=8*L+2*J
    E=[(u+8*i,v+8*i) for i in range(L) for u,v in P]
    labels=[]
    for b in range(2):
        label=[tag[v]+(2*b if len(A[v])==1 else b) for v in range(len(A))]
        labels.append(label)
        E+=[(label[u],label[v]) for u,v in T]
    black=list(range(10*L,10*L+2*m))
    rungs=[v for v in inner if len(A[v])==2]
    E+=[(tag[v],tag[v]+1) for v in rungs]
    E+=[(8*i+3,8*((i+1)%L)+1) for i in range(L)]
    require(len(set(tuple(sorted(p)) for p in E))==len(E)==3*n//2)
    require(Counter(v for e in E for v in e)==Counter({v:3 for v in range(n)}))
    for f in labels:
        U=set(f)
        require({tuple(sorted((f[u],f[v]))) for (u,v) in T}==
                {tuple(sorted((u,v))) for (u,v) in E if u in U and v in U},'induced')
    return A,leaves,rungs,labels,n,E,black

def cert(T,tables):
    A,leaves,rungs,labels,n,E,black=graph(T)
    L=len(leaves);m=len(T)
    # Justification of the negative answers. No tree edge joins two leaves.
    # A missing tree edge therefore affects at most one pole. The other
    # poles force the ring values equal all the way around. XOR at each
    # pole then forces its two tree values equal even at the affected pole.
    # Sum over the two copies on one side of each tree edge. Check every
    # boundary used in these identities against the actual graph.
    require(all(len(A[u])>1 or len(A[v])>1 for u,v in T))
    ring=len(E)-L
    for i,v in enumerate(leaves):
        U=set(range(8*i,8*i+8));k=A[v][0][1]
        ports=[10*L+k,10*L+m+k,ring+(i-1)%L,ring+i]
        require([next(u for u in E[j] if u in U)-8*i for j in ports]==pins)
        require(set(ports)=={j for j,(a,b) in enumerate(E) if (a in U)!=(b in U)})
    for j,(u,v) in enumerate(T):
        U={u};q=[u]
        for a in q:
            for b,k in A[a]:
                if k!=j and b not in U:U.add(b);q.append(b)
        S={f[a] for a in U for f in labels if len(A[a])>1}
        cut={k for k,(a,b) in enumerate(E) if (a in S)!=(b in S)}
        for a in U:
            if len(A[a])==1:
                k=A[a][0][1]
                cut^={10*L+k,10*L+m+k}
        require(cut=={10*L+j,10*L+m+j},'uncancelled boundary',j)
    # Explicit base and white-edge witnesses.
    W={}
    for j in [None,*range(10*L),*range(10*L+2*m,len(E))]:
        hole=None
        if j is not None and j>=ring:
            i=j-ring
            x,y=color(A,leaves[i],False,leaves[(i+1)%L])
            z=[int(k!=i) for k in range(L)]
        elif j is not None and j>=10*L+2*m:
            x,y=color(A,rungs[j-10*L-2*m],True)
            z=[1]*L
        else:
            x,y=color(A);c=1
            if j is not None:
                hole=j//10
                c=1 if x[A[leaves[hole]][0][1]]!=1 else 2
            z=[c]*L
        w=[]
        for i,v in enumerate(leaves):
            k=A[v][0][1]
            w.extend(tables[j%10 if i==hole else None][x[k],y[k],z[i-1],z[i]])
        w+=x+y+[x[A[v][0][1]]^x[A[v][1][1]] for v in rungs]+z
        require(valid(n,E,w,j),'witness',j)
        W['base' if j is None else str(j)]=''.join(map(str,w))
    require(len(W)+len(black)==len(E)+1)
    return dict(tree=T,n=n,edges=E,embedded_vertices=labels,black=black,flows=W)

def cyclic_check(n,E):
    # Removing two vertex-disjoint edges must leave a connected bridgeless
    # graph. Here we check this by DFS using a low-link value.
    adj=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E):adj[a].append((b,i));adj[b].append((a,i))
    for i,(a,b) in enumerate(E):
        for j,(c,d) in enumerate(E[:i]):
            if len({a,b,c,d})<4:continue
            time=[0]*n;order=0
            def dfs(v,last):
                nonlocal order
                order+=1;time[v]=order;lo=order
                for u,k in adj[v]:
                    if k==last or k==i or k==j:continue
                    if time[u]:lo=min(lo,time[u])
                    else:
                        l=dfs(u,k)
                        require(l<=time[v],'bridge',i,j,k)
                        lo=min(lo,l)
                return lo
            dfs(0,-1)
            require(order==n,'disconnected',i,j)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--limit',type=int,default=10)
    p.add_argument('--radius',type=int,default=6)
    args=p.parse_args()
    tables=table()
    examples=[];stats=Counter();tests=0
    for T in trees(args.limit):
        stats[len(T)+1]+=1
        if len(T)==1:
            n,E,B=ladder(2,'petersen')
            require(len(B)==2 and len({v for i in B for v in E[i]})==4)
            require(B==[i for i,x in analyze(n,E).items() if i is not None and x is None])
        else:
            obj=cert(T,tables)
            n,E,B=obj['n'],obj['edges'],obj['black']
            if len(T)==3 or len(T)==7 and len(examples)<5:examples.append(obj)
            if n<=26:
                ans=analyze(n,E)
                require(B==[i for i,x in ans.items() if i is not None and x is None])
                tests+=1
        cyclic_check(n,E)
        print('tree',len(T)+1,'G',n,'black',len(B),'white',len(E)-len(B),flush=True)
    print('counts',dict(stats),'direct additional checks',tests,flush=True)
    T=ball(args.radius)
    big=cert(T,tables)
    print('radius',args.radius,'T',len(T)+1,'G',big['n'],'black',len(big['black']),
          'white',len(big['flows'])-1,flush=True)
    raw=json.dumps(dict(limit=args.limit,counts=dict(stats),examples=examples,
                       radius=args.radius,ball=big),separators=(',',':')).encode('ascii')
    Path('certificates/black_trees.json.gz').write_bytes(gzip.compress(raw,compresslevel=9,mtime=0))

if __name__=='__main__':main()
