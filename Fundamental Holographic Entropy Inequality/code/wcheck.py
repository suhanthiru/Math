"""Eight-terminal-name lift. Check normal, 26 input words, obstruction, validity
and supporting rank from scratch. No numerical or SAT solver is required.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
from rank import flowcut,subsets,basis
from verify import geom,unpack,require,distance
from interval_check import LEFT,RIGHT,CAP,enumerate_core,covers
from boxcheck import data

def get(path):
    return json.loads(Path(path).read_text())
def letters(S):
    return ''.join('ABCDEFGH'[j] for j in sorted(S))
def project(v):
    n,L,R,step,legal=geom(v,1,'real')
    require(n==8,'eight named parties')
    for a,b in combinations(range(n+1),2):
        def bell(K):
            return sum(d for S,d in K if (a in S)^(b in S))
        require(bell(L)==bell(R),'superbalance')
    # Delete H. This is a projection of graph entropies with H isolated.
    old=[0]*127
    for X,c in zip(subsets(8),v,strict=True):
        if X&127:old[subsets(7).index(X&127)]+=c
    require(old==get('records/hip.json')["V7'"],'old projection')
    def labels(side):
        a=Counter()
        for S,w in side:
            if 0 in S:a[letters(S-{0,7})]+=w
        return dict(a)
    require(labels(L)==dict.fromkeys(LEFT,2),'left masses')
    require(labels(R)==dict(zip(RIGHT,CAP)),'right masses')
    stars=[[(j,S,a) for j,(S,a) in enumerate(L) if 0 in S and letters(S-{0,7})==D]
            for D in LEFT[3:]]
    integrals=[j for j,t in enumerate(stars) if len(t)==1]
    require(len(integrals)<=1,'split stars')
    omitted=integrals[0] if integrals else 3
    def take(c):
        x=[0]*len(L)
        for h,I in zip(c,stars,strict=True):
            # For a half star take the larger region including H first.
            for j,S,a in sorted(I,key=lambda v:-len(v[1])):
                if h>=a:x[j]=a;h-=a
            require(h==0,'midpoint')
        require(legal(x),'word is not realizable')
        require(tuple(sum(x[j] for j,(S,w) in enumerate(L) if p in S) for p in range(1,7))
                ==covers(c,LEFT[3:]),'coverage')
        return tuple(x)
    # This permutation only changes which patterns are queried. The true
    # triangle capacities on the right remain in the original order.
    def perm(c):
        c=list(c);c[omitted],c[3]=c[3],c[omitted]
        return tuple(c)
    core=list(map(perm,get('certificates/tetra26.json')))
    require(len(core)==26,'core size')
    actual=list(map(take,core))
    require(len(set(actual))==len(core),'embedding')
    for (c,x),(d,y) in combinations(zip(core,actual),2):
        require(distance(c,d)==distance(x,y),'ambient distances')
    result,nodes=enumerate_core([(0,0,0)+c for c in core],
                                 frozenset(3+i for i in range(4) if i!=omitted))
    require(result is None,'interval obstruction failed')
    # Also check that all single, pair and triple points used in the proof
    # with whole stars are in the merged realizable domain.
    for k in (1,2,3):
        for J in combinations(range(4),k):take(tuple(2*int(i in J) for i in range(4)))
    return dict(omitted=omitted,points=len(actual),pairs=len(actual)*(len(actual)-1)//2,nodes=nodes)

def validity(v,path):
    n,L,R=unpack(v,2)
    return data(v,path,[a for S,a in L],[0]*len(L),2)[1]

def tight(v,graphs):
    A=[flowcut(g,8) for g in graphs]
    require(all(sum(a*b for a,b in zip(row,v,strict=True))==0 for row in A),'not tight')
    indices=[]
    for prime in [1000003,1000033]:
        I,J=basis(A,prime)
        require(len(I)==len(graphs),'dependent tight graphs')
        indices.append([i for i in range(255) if i not in J])
    return A,indices

def run(name='W8'):
    v=get(f'records/{name}.json')
    print(name,'local obstruction',project(v),flush=True)
    print(name,'doubled table',validity(v,f'certificates/{name}.bits.gz'),flush=True)
    G=get(f'certificates/{name}_tight.json')
    require(G['parties']==8 and G['q']==v,'rank metadata')
    A,J=tight(v,G['graphs'])
    require(A==get(f'records/{name}_entropy.json'),'entropy rows')
    print(name,'tight rank at least',len(A),'omitted columns',J,flush=True)
    return len(A)

if __name__=='__main__':run()
