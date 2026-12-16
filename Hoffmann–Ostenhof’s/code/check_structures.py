"""Check switching and directed-path implications by exhaustive local tests.

Enumerate all even complementary factors, all their alternating sign
choices, all pairs of matchings differing on a single circuit and all
Tait colorings of the chosen factor, up to global color interchange.
"""
import argparse
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import gzip
from flows import graph6
from factors import factors

def require(t,*args):
    if not t:raise ValueError(args)

def check_directed(M,F,E,pos,white,counts):
    node={u:j for j in M for u in E[j]}
    adj={j:[] for j in M}
    for j in F:
        u,v=E[j]
        if u not in pos:u,v=v,u
        require(u in pos and v not in pos,'signs')
        adj[node[u]].append((node[v],j))
    counts['sign choices up to reversal']+=1
    for r,row in adj.items():
        for t,e in row:
            work=[r];seen={r}
            for v in work:
                for z,j in adj[v]:
                    if j!=e and z not in seen:
                        seen.add(z);work.append(z)
            if t in seen:
                counts['shortcut occurrences']+=1
                require(e in white,'shortcut',e)
    cycles=[]
    def visit(v,r,S):
        for z,j in adj[v]:
            if z==r:cycles.append(S)
            elif z>r and z not in S:visit(z,r,S|{z})
    for r in M:visit(r,r,{r})
    for X,Y in combinations(cycles,2):
        if len(X&Y)==1:
            counts['single intersections']+=1
            require((X&Y)<=white,'meeting',X,Y)

def check(E,n,mask,base):
    counts=Counter()
    allM=[(frozenset(M),C) for M,C,I in factors(n,E)]
    white={i for i in range(len(E)) if mask>>i&1}
    counts['graphs']=1
    for M,C in allM:
        if any(len(c)%2 for c in C):continue
        counts['even complements']+=1
        F=set(range(len(E)))-M
        # Recover cycle order independently of the component search.
        nbr=[[] for _ in range(n)]
        for j in F:
            u,v=E[j];nbr[u].append((j,v));nbr[v].append((j,u))
        V=[];U=[]
        for comp in C:
            v=comp[0];L=[];Z=[];prev=None
            while v not in L:
                L.append(v)
                j,v=next(t for t in nbr[v] if t[0]!=prev)
                Z.append(j);prev=j
            require(v==L[0] and set(L)==set(comp),'bad order')
            V.append(L);U.append(Z)
        for opt in product([0,1],repeat=len(C)-1):
            q=(0,)+opt
            pos={v for t,a in zip(V,q) for v in t[a::2]}
            check_directed(M,F,E,pos,white,counts)
            B={i for t,a in zip(U,q) for i in t[a::2]}
            for N,R in allM:
                if N==M:continue
                W=N^M
                boundary={}
                for j in N-M:
                    for u in E[j]:boundary[u]=j
                unseen=set(boundary);front=[next(iter(unseen))]
                route={a:j for j in W for a in E[j] if j in M}
                for u in front:
                    if u not in unseen:continue
                    unseen.remove(u)
                    for j in (boundary[u],route[u]):
                        a,b=E[j];front.append(a^b^u)
                if unseen:continue
                counts['alternating switches']+=1
                marks={j for j in M-N if sum(boundary[u] in B for u in E[j])==1}
                for t in R:
                    k=sum(E[j][0] in t for j in marks)
                    require(len(t)%2==k%2,'parity',M,N,t)
                if len(marks)==2 and all(len(t)%2==0 for t in R):
                    counts['two marks together']+=1
                    for t in U:
                        one=set(t)&W
                        if len(one)==1:
                            j=next(iter(one));a,b=E[j]
                            require(any(a in c and b in c for c in R) and j in white,'one turn',j)
                            counts['single-turn chords']+=1
    require((base!='-')==bool(counts['even complements']),'base')
    return counts

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-n',type=int,default=14)
    a=p.parse_args()
    for n in range(4,a.max_n+1,2):
        result=Counter()
        with gzip.open(Path('data/tables')/f'cub{n:02d}.g6.tsv.gz','rt') as f:
            for row in f:
                g,b,d,x,m,*rest=row.split()
                N,E=graph6(g)
                require(N==n,'order')
                result.update(check(E,n,0 if m=='-' else int(m,16),x))
        print(n,dict(result),flush=True)

if __name__=='__main__':main()
