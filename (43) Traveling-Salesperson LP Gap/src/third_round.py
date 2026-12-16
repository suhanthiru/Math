"""Build 45 spanning Eulerian multigraphs for a third-integral binary hierarchy.
Standard library only. Works with labelled edges; all conditions are checked.
"""
from collections import defaultdict, Counter, deque
from dataclasses import dataclass,field
from itertools import combinations, product
from pathlib import Path
import json


def require(ok,why):
    if not ok: raise ValueError(why)


@dataclass
class Piece:
    # bundles [left exterior, right exterior, internal]
    bundles:tuple
    # neighbors at corners 0=(0,1), 1=(1,2), 2=(2,0)
    children:tuple
    marks:list=field(default_factory=lambda:[None,None,None])


def hierarchy(n,edges,q=3,root=0):
    """Edges is a list of labelled endpoint pairs including parallel copies.
    Returns children-first, final index is the top triangle.
    """
    require(n>=3 and 0<=root<n,'order')
    boundary={i:set() for i in range(n)}
    for i,(u,v) in enumerate(edges):
        require(0<=u<n and 0<=v<n and u!=v,'edge')
        boundary[u].add(i);boundary[v].add(i)
    require(all(len(b)==2*q for b in boundary.values()),'weighted degree')
    owner={i:None for i in range(n)}
    pieces=[]
    # Scan outside the root for two sets with a tight union.
    while len(boundary)>2:
        match=None
        users=defaultdict(list)
        for v,ports in boundary.items():
            if v!=root:
                for i in ports:users[i].append(v)
        pairs=Counter(tuple(us) for us in users.values() if len(us)==2)
        for (u,v),num in pairs.items():
            require(num<=q,'cut violation')
            if num==q: match=(u,v);break
        if match is None:raise ValueError('not a binary hierarchy')
        u,v=match
        D,E=boundary.pop(u),boundary.pop(v)
        t=n+len(pieces)
        B=tuple(tuple(sorted(g)) for g in (D-E,E-D,D&E))
        pieces.append(Piece(B,(None,owner[v],owner[u])))
        boundary[t]=D^E
        owner[t]=len(pieces)-1
    require(set(boundary[root])==set(pieces[-1].bundles[0]+pieces[-1].bundles[1]),'root boundary')
    return pieces


def mark(pieces):
    for node in reversed(pieces):
        for i in range(3):
            if node.marks[i] is not None:continue
            A,B=(set(node.bundles[t%3]) for t in (i,i+1))
            j=node.children[i]
            if j is None:
                node.marks[i]={min(A),min(B)}
                continue
            child=pieces[j]
            C,D=map(set,child.bundles[:2])
            require(A|B==C|D,'broken hierarchy')
            if len(A&C)<2:C,D=D,C
            s=(A^C) if A!=C else {min(A),min(B)}
            require(all(len(group&s)==1 for group in (A,B,C,D)),'mark')
            child.marks[0]=node.marks[i]=s


def order(node):
    """Relabel each triple. Consecutively locate the misaligned marks."""
    disagree=set();bundles=[]
    for j,B in enumerate(node.bundles):
        x,=node.marks[j]&set(B)
        y,=node.marks[(j-1)%3]&set(B)
        if x!=y:disagree.add(j)
        bundles.append(([x,y] if x!=y else [x])+sorted(set(B)-{x,y}))
    k=len(disagree)
    rot=next(i for i in range(3) if {(i+j)%3 for j in range(k)}==disagree)
    return k,bundles[rot:]+bundles[:rot]


def multitable(node,tables):
    k,b=order(node)
    z=[0]*3;rows=[]
    for i,tag in enumerate(tables[k]):
        row={}
        for j,B in enumerate(b):
            a=tag//(100,10,1)[j]%10
            if i<30:
                row[B[a]]=1
            elif a==3:
                row[B[z[j]%3]]=2
                z[j]+=1
            else:
                for d in range(3):
                    if d!=a:row[B[d]]=1
        rows.append(row)
    require(z==[9,9,9],'blank count')
    return rows


def round_thirds(n,E,root=0,tables=None):
    """E is a list of (u,v,3*x_uv) with zero-based vertices.
    Result is a 45 by m matrix of integer edge multiplicities.
    """
    if tables is None: tables=json.loads(Path('cert/third.json').read_text())
    labelled=[];agg=[]
    for idx,(u,v,w) in enumerate(E):
        require(type(w) is int and 1<=w<=3,'scaled weight')
        labelled.extend([(u,v)]*w);agg.extend([idx]*w)
    pieces=hierarchy(n,labelled,3,root)
    mark(pieces)
    out=[[0]*len(labelled) for _ in range(45)]
    for i in reversed(range(len(pieces))):
        p=pieces[i]
        table=multitable(p,tables)
        if i==len(pieces)-1:
            for R,row in zip(out,table):
                for j,c in row.items():R[j]=c
        else:
            outside=p.bundles[0]+p.bundles[1]
            by=defaultdict(list)
            for row in table:by[tuple(row.get(j,0)%2 for j in outside)].append(row)
            for R in out:
                key=tuple(R[j]%2 for j in outside)
                require(by[key],'unmatched parity')
                row=by[key].pop()
                for e in p.bundles[2]: R[e]=row.get(e,0)
    require(all(sum(z)==20 for z in zip(*out)),'label load')
    walks=[]
    for R in out:
        a=[0]*len(E)
        for j,t in enumerate(R):a[agg[j]]+=t
        walks.append(a)
    verify(n,E,walks)
    return walks


def verify(n,E,walks):
    require(len(walks)==45,'row count')
    for w in walks:
        require(len(w)==len(E) and all(type(i)==int and i>=0 for i in w),'multiplicities')
        adj=[set() for _ in range(n)]
        deg=[0]*n
        for (u,v,_),a in zip(E,w):
            if a:
                adj[u].add(v);adj[v].add(u)
                deg[u]+=a;deg[v]+=a
        require(all(d>=2 and d%2==0 for d in deg),'even degrees')
        seen={0};todo=[0]
        for v in todo:
            for j in adj[v]:
                if j not in seen:seen.add(j);todo.append(j)
        require(len(seen)==n,'connectivity')
    for z,(_,_,a) in zip(zip(*walks),E):
        require(sum(z)==20*a,'collapsed loads')


def elementary_checks(tables):
    # Independent tally by sets of ports; compare all 64 subsets with the law.
    S=[[6,2,2],[2,4,4],[2,4,4]]
    P=[[1,0,0,1],[0,0,0,2],[0,0,0,2],[1,2,2,4]]
    law=Counter()
    def odd(x,y,mode):
        def mask(z):
            return ({z} if mode else (set(range(3))-{z} if z<3 else set()))
        return tuple(sorted(mask(x)|{i+3 for i in mask(y)}))
    for M in [S,P]:
        for x,r in enumerate(M):
            for y,k in enumerate(r):
                if k:law[odd(x,y,M==S)]+=k
    for perm in [(3,1,2,0,4,5),(0,2,1,3,4,5),(0,1,2,3,5,4),(3,4,5,0,1,2)]:
        L=Counter({tuple(sorted(perm[i] for i in mask)):w for mask,w in law.items()})
        require(L==law,'wrong symmetry')
    require(len(tables)==4,'table count')
    for k,values in enumerate(tables):
        require(len(values)==45,'table size')
        for i in range(3):
            j=(i+1)%3
            C=Counter()
            for t,z in enumerate(values):
                vals=list(map(int,str(z).zfill(3)))
                require(len(vals)==3 and max(vals)<(3 if t<30 else 4),'code')
                x,y=vals[i],vals[j]
                if j<k and y<2:y=1-y
                C[odd(x,y,t<30)]+=1
            require(C==law,'table projection')


if __name__=='__main__':
    elementary_checks(json.loads(Path('cert/third.json').read_text()))
    print('45-row marginals, permutations and port symmetry OK')
