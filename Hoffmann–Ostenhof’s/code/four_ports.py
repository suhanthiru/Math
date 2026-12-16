"""Four-port transfer tests with labeled witnesses and all two-type caps.

Use exact Klein flows. A port color of zero denotes a deleted cut edge.
A type is 0 for all equal, or the position 1,2,3 agreeing with position 0.
"""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import argparse,gzip,json
from flows import boundary,graph6,analyze

def require(cond,*msg):
    if not cond:raise ValueError(msg)

def states(s):
    w=tuple(map(int,s))
    require(len(w)==4 and min(w)>0 and w[0]^w[1]^w[2]^w[3]==0,'state',s)
    if len(set(w))==1:return 0
    return w.index(w[0],1)

def types(B):return {states(s) for s in B}

def cuts(n,E):
    # One side contains vertex zero. Both shores are required to contain cycles.
    adj=[set() for _ in range(n)]
    for a,b in E:adj[a].add(b);adj[b].add(a)
    def cyclic(S):
        unseen=set(S)
        while unseen:
            u=next(iter(unseen));q=[u];unseen.remove(u);d=0
            for v in q:
                d+=len(adj[v]&S)
                for x in adj[v]&unseen:
                    q.append(x);unseen.remove(x)
            if d>=2*len(q):return True
        return False
    U=set(range(n))
    for k in range(4,n-3,2):
        for R in combinations(range(1,n),k-1):
            S={0,*R}
            I=[j for j,(a,b) in enumerate(E) if (a in S)!=(b in S)]
            if len(I)==4 and cyclic(S) and cyclic(U-S):yield S,U-S,I

def pins_edges(E,S,I):
    ix={u:i for i,u in enumerate(sorted(S))}
    pins=[ix[a] if a in S else ix[b] for a,b in (E[j] for j in I)]
    base=[j for j,(a,b) in enumerate(E) if a in S and b in S]
    return pins,[(ix[a],ix[b]) for a,b in (E[j] for j in base)],base

def close(E,S,I,pair):
    pins,F,base=pins_edges(E,S,I)
    n=len(S)
    j=next(iter(pair-{0})) if 0 in pair else next(iter({1,2,3}-pair))
    a,b=pins[0],pins[j]
    c,d=[pins[z] for z in range(1,4) if z!=j]
    if 0 in pair:
        return n,F+[(a,b),(c,d)],base
    return n+2,F+[(a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)],base

def verify(g,n,E,S,T,I,mask,stats,reps):
    parts=[]
    for X in [S,T]:
        pins,F,J=pins_edges(E,X,I)
        B={j:boundary(n,E,X,I,j)[1] for j in [None,*J,*I]}
        parts.append((types(B[None]),J,B))
        for j,M in B.items():
            stats['boundary queries']+=1
            if j in I:
                require(all(w[I.index(j)]=='0' and set(w)==set('0123') for w in M),'bad hole')
                require(len(M) in (0,6),'port orbit missing')
            else:
                Z=types(M)
                require(len(M)==6*len(Z)-3*(0 in Z),'incomplete orbit')
                require(len(Z)!=1,'singleton',g,X,I,j,Z)
        key=''.join(map(str,sorted(types(B[None]))))
        stats['side '+key]+=1
        if key not in reps:
            reps[key]={'g':g,'vertices':sorted(X),'cut':I,'pins_local':pins,'internal_ids':J,
                   'witnesses':{('base' if j is None else str(j)):Z for j,Z in B.items()}}
    (A,J,B),(U,K,C)=parts
    require(A&U,'empty intersection',g,I)
    for j in range(len(E)):
        good=set(B.get(j,B[None]))&set(C.get(j,C[None]))
        require(bool(good)==bool(mask&(1<<j)),'join',g,j)
        stats['joined deletions']+=1
    for X,(A,J,B),(U,K,C) in [(S,*parts),(T,*parts[::-1])]:
        worked=False
        for i,j in combinations(sorted(U),2):
            Z={i,j}
            if not A&Z:continue
            worked=True
            m,F,base=close(E,X,I,Z)
            require(base==J,'order')
            H=analyze(m,F)
            require(H[None] is not None,'failed compatible cap',g,I,Z)
            stats['valid caps']+=1
            for u,h in enumerate(J):
                require((H[u] is not None)==bool(types(B[h])&Z),'wrong cap',g,I,Z,h)
                if H[u] is not None:require(mask&(1<<h),'false transfer',g,I,Z,h)
                stats['internal transfer tests']+=1
        require(worked,'no cap')
    stats['cuts']+=1

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-n',type=int,default=12)
    a=p.parse_args()
    stats=Counter();reps={}
    for n in range(4,a.max_n+1,2):
        with gzip.open(f'data/tables/cub{n:02d}.g6.tsv.gz','rt') as f:
            for row in f:
                g,b,d,x,w,*_=row.split()
                if x=='-':continue
                N,E=graph6(g)
                require(N==n,'order')
                for S,T,I in cuts(n,E):
                    verify(g,n,E,S,T,I,int(w,16),stats,reps)
        print(n,dict(sorted(stats.items())),flush=True)
    Path('certificates/four_ports.json').write_bytes((json.dumps(reps,indent=1)+'\n').encode('ascii'))
if __name__=='__main__':main()
