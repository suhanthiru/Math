"""The (3,3)-pole for the cyclic-connectivity-six construction.

The source graph is the unique order-30 girth-six snark in the House
of Graphs file Generated_graphs.30.06.sn.cyc4.g6. The code derives the
piece from this copy, verifies the assertions and stores witnesses.
No downloads or third-party packages are needed.
"""
from collections import Counter
from hashlib import sha256
from itertools import product,combinations
import json
from pathlib import Path
from flows import graph6,flow,valid,direct
from factors import factors

SOURCE=']D@Q?UGOGA?????Dc???PG???GGC??O???CG??g???E???F_??_@??O??a???CG?????o????w'
DIGEST='50879b612abba733137ec833af3ae0f5030b73424259c43ae39d73d13e6eb79f'
REMOVED=(0,10)
PINS=[2,7,22,6,13,15]
Y=[(1,2),(0,4),(2,4),(0,5),(3,6),(5,6),(3,7),(0,8),(7,8),
   (8,11),(9,11),(10,11),(1,12),(12,13),(1,14),(14,15),(5,16),
   (3,17),(9,18),(14,18),(10,19),(12,19),(16,20),(17,20),(18,21),
   (19,21),(20,21),(16,22),(4,23),(17,23),(9,24),(13,24),(10,25),
   (15,25),(22,26),(23,26),(24,27),(25,27),(26,27)]
C=(1,2,3)
FILE=Path('certificates/six_pole.json')

def need(p,*context):
    if not p:raise ValueError(context)

def derive():
    need(sha256((SOURCE+'\n').encode('ascii')).hexdigest()==DIGEST)
    n,E=graph6(SOURCE)
    need(n==30 and len(E)==45)
    ix={v:i for i,v in enumerate(v for v in range(n) if v not in REMOVED)}
    D=[(ix[u],ix[v]) for u,v in E if u in ix and v in ix]
    pins=[ix[v]for u in REMOVED for v in sorted(t for e in E if u in e for t in e if t!=u)]
    need(D==Y and pins==PINS and not any(x in pins and y in pins for x,y in Y))
    need(Counter(u for e in Y+[(p,) for p in pins] for u in e)==Counter({i:3 for i in range(28)}))
    dist=Counter()
    for _,circuits,_ in factors(n,E):
        d=sum(len(c)%2 for c in circuits)
        need(d>0,'even factor')
        dist[d]+=1
    need(flow(n,E) is None and direct(n,E) is None)
    print('Perfect matchings by number of odd circuits in the complement',dict(dist),flush=True)
    return dict(dist)

def small_sets(n,E):
    adj=[set() for _ in range(n)]
    for a,b in E:adj[a].add(b);adj[b].add(a)
    A={frozenset([u]) for u in range(n)}
    for _ in range(3):
        A={s|{v} for s in A for u in s for v in adj[u] if v not in s}
    return sorted(tuple(sorted(x)) for x in A)

def cut_paths(n,E,pins,s):
    """Only seek six disjoint paths from the connected 4-set to distinct ports.
    An undirected unit edge gets residual capacity two in the reverse direction.
    Paths extracted from the final flow are then checked independently.
    """
    links=E+[(v,n) for v in pins]
    adj=[{} for _ in range(n+1)]
    for u,v in links:adj[u][v]=adj[v][u]=1
    def route(k):
        q=list(s);prev={u:None for u in q}
        for u in q:
            for v in sorted(adj[u]):
                if adj[u][v]>=k and v not in prev:prev[v]=u;q.append(v)
            if n in prev:break
        need(n in prev,'failed cut check',s,q)
        p=[n]
        while p[-1] not in s:p.append(prev[p[-1]])
        for v,u in zip(p,p[1:]):
            adj[u][v]-=1;adj[v][u]+=1
        return p[::-1]
    for _ in range(6):route(1)
    for u in adj:
        for v in u:u[v]=2-u[v]
    return [route(2) for _ in range(6)]

def verify_paths(n,E,pins,cert):
    links={tuple(sorted(e)) for e in E+[(v,n) for v in pins]}
    # The independent generation tests every 4-set via a short connectivity check.
    for s in combinations(range(n),4):
        first={s[0]}
        for _ in range(3):
            first.update(v for v in s if any(tuple(sorted((u,v))) in links for u in first.copy()))
        need((s in cert)==(len(first)==4),'4-set list',s)
    for s,paths in cert.items():
        used=set()
        need(len(paths)==6)
        for p in paths:
            need(p[0] in s and p[-1]==n and len(set(p))==len(p))
            for x,y in zip(p,p[1:]):
                e=tuple(sorted((x,y)))
                need(e in links and e not in used,'edge disjointness',s,e)
                used.add(e)

def geometry():
    A=[[]for _ in range(28)]
    for u,v in Y:A[u].append(v);A[v].append(u)
    q=[0];seen={0}
    for v in q:
        for w in A[v]:
            if w not in seen:q.append(w);seen.add(w)
    need(len(seen)==28)
    odd=[]
    def paths(q):
        if len(q)>1 and q[0] in A[q[-1]] and len(q)>2:
            need(len(q)>=6,'small cycle',q)
            if len(q)%2:odd.append(q)
        if len(q)<11:
            for v in sorted(A[q[-1]]):
                if v not in q and v>q[0]:paths(q+[v])
    for i in range(28):paths([i])
    need(odd,'odd circuit')
    w=min(odd,key=lambda q:(len(q),q))
    print('Girth at least six. Odd circuit',w,flush=True)
    cert={s:cut_paths(28,Y,PINS,s) for s in small_sets(28,Y)}
    verify_paths(28,Y,PINS,cert)
    need(len(cert)==154)
    print('Six disjoint paths checked for each of',len(cert),'connected 4-sets.',flush=True)
    return w,[[s,p]for s,p in cert.items()]

def total(a):
    return a[0]^a[1]^a[2]

def tables():
    T={}
    def find(h,a):
        f=flow(28,Y,h,zip(PINS,a))
        if f is not None:
            need(valid(28,Y,f,h,zip(PINS,a)))
            T[h,a]=f
        return f is not None
    for a in product(C,repeat=6):
        s=total(a)
        if s!=total(a[3:]):continue
        need(find(None,a)==bool(s),'base',a)
    need(len(T)==147)
    # Port deletion: the pair opposite has unrestricted common value.
    for j in range(6):
        for s in C:
            for r in C:
                for x in C:
                    if x==s:continue
                    a=[x,x^s];a.insert(j%3,0)
                    b=[s,r,r]
                    need(find(None,tuple(a+b if j<3 else b+a)),'port',j,s,r,x)
    need(len(T)==147+108)
    # One internal zero with the original triple sums preserved.
    choices={}
    for h in range(39):
        for s in C:
            for x,y in product(C,repeat=2):
                if find(h,(s,x,x,s,y,y)):
                    choices[h,s]=x,y
                    break
            else:raise ValueError(('internal',h,s))
    need(len(T)==147+108+117)
    print('States checked: 147 base, 108 port deletions, 117 internal deletions.',flush=True)
    print('With common total 1, exceptions to auxiliary pair 1,1 at both ends:',
          [(h,choices[h,1]) for h in range(39) if choices[h,1]!=(1,1)],flush=True)
    return T,choices

def main():
    dist=derive()
    w,paths=geometry()
    T,choices=tables()
    cert=dict(graph6=SOURCE,removed=REMOVED,edges=Y,pins=PINS,matching_counts=dist,
              odd=w,disjoint_paths=paths,
              witnesses=[[h,a,f] for (h,a),f in T.items()])
    FILE.write_bytes((json.dumps(cert,separators=(',',':'))+'\n').encode('ascii'))

if __name__=='__main__':main()
