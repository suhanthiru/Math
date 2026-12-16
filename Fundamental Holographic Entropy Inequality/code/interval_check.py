"""Independent, solver-free checks of the A--O interval, including cores.
No import from the SAT encoder. Only Python standard-library modules needed.
"""
from itertools import product,combinations
from functools import lru_cache
from collections import deque
from pathlib import Path
from verify import unpack,require,distance,read
import json
LEFT=('BC','DE','FG','BDF','BEG','CDG','CEF')
RIGHT=('B','D','F','BDG','BEF','CDF','CEG','BCDEFG')
CAP=(2,2,2,1,1,1,3,2)
P='BCDEFG'

def project(v):
    n,L,R=unpack(v)
    require(n==7,'seven named parties')
    for i in range(n):
        a=sum(w for S,w in L if i in S)
        b=sum(w for S,w in R if i in S)
        require(a==b,'terminal length')
    def terms(K):
        return {''.join('ABCDEFG'[i] for i in sorted(M-{0})):a for M,a in K if 0 in M}
    require(terms(L)==dict.fromkeys(LEFT,2),'left projection')
    require(terms(R)==dict(zip(RIGHT,CAP)),'right projection')
    for party in P:
        require(sum(2 for X in LEFT if party in X)==sum(a for X,a in zip(RIGHT,CAP) if party in X),'projected pin lengths')

def covers(row,terms):
    return tuple(sum(t for t,X in zip(row,terms) if p in X) for p in P)
def le(x,z):
    return all(a<=b for a,b in zip(x,z,strict=True))

@lru_cache(None)
def candidates(r):
    return [(z,covers(z,RIGHT)) for z in product(*(range(a+1) for a in CAP)) if sum(z)==r]

def possible(x):
    a=covers(x,LEFT)
    return tuple(z for z,b in candidates(sum(x)) if le(a,b))

def enumerate_core(points,S):
    """Find a consistent assignment or exhaust the domains by binary supports.
    Domains are represented by bitsets. The queue removes only labels having
    no partner at a particular other point. Branches exhaust the surviving set.
    """
    X=[tuple(u) for u in points]
    require(len(set(X))==len(X),'duplicate point')
    for x in X:
        require(len(x)==7 and all(type(v)is int and v in ((0,1,2) if i in S else (0,2)) for i,v in enumerate(x)),'input')
    z=list(map(possible,X))
    k=len(X)
    full=[(1<<len(a))-1 for a in z]
    support=[[] for _ in X]
    for i,j in combinations(range(k),2):
        d=distance(X[i],X[j])
        if d>=sum(X[i])+sum(X[j]):continue
        a=[0]*len(z[i]);b=[0]*len(z[j])
        for u,x in enumerate(z[i]):
            for v,y in enumerate(z[j]):
                if distance(x,y)<=d:
                    a[u]|=1<<v;b[v]|=1<<u
        if any(m!=full[j] for m in a):
            support[i].append((j,b))
            support[j].append((i,a))
    calls=0
    def visit(dom,Q):
        nonlocal calls
        calls+=1
        if 0 in dom:return None
        while Q:
            i=Q.popleft()
            for j,pairs in support[i]:
                old=dom[j];D=old
                while D:
                    bit=D&-D
                    if not pairs[bit.bit_length()-1]&dom[i]:dom[j]^=bit
                    D^=bit
                if dom[j]!=old:
                    if not dom[j]:return None
                    Q.append(j)
        _,_,j=min(((m.bit_count(),-len(support[j]),j) for j,m in enumerate(dom)
                     if m.bit_count()>1),default=(0,0,-1))
        if j<0:return [z[i][m.bit_length()-1] for i,m in enumerate(dom)]
        D=dom[j]
        while D:
            bit=D&-D
            sub=dom.copy();sub[j]=bit
            result=visit(sub,deque([j]))
            if result is not None:return result
            D^=bit
        return None
    result=visit(full.copy(),deque(range(k)))
    return result,calls

def check_chart(S,rows):
    axes=[(0,1,2) if i in S else (0,2) for i in range(7)]
    T={}
    for x,y in zip(product(*axes),rows,strict=True):
        require(len(y)==8 and y.isascii() and y.isdigit(),'output')
        z=tuple(map(int,y))
        require(le(z,CAP) and sum(x)==sum(z) and le(covers(x,LEFT),covers(z,RIGHT)),'chart node')
        # Earlier tuples include every immediate predecessor.
        for i,a in enumerate(x):
            if a:
                parent=x[:i]+(a-(1 if i in S else 2),)+x[i+1:]
                require(le(T[parent],z),'chart edge')
        T[x]=z
    for p in P:
        pin=tuple(2*int(p in X) for X in LEFT)
        require(T[pin]==tuple(b*int(p in Y) for Y,b in zip(RIGHT,CAP)),'pin')
    return len(T)
def run(v):
    project(v)
    root=Path('certificates')
    charts=read(root/'interval_charts.json.gz')
    pos=[];neg=[];stats={}
    for key,z in charts.items():
        S=frozenset(map(int,key))
        require(S<=set(range(7)),'axis')
        check_chart(S,z)
        pos.append(S)
    cores=json.loads((root/'interval_cores.json').read_text())
    for key,X in cores.items():
        S=frozenset(map(int,key))
        require(S<=set(range(7)),'axis')
        if key=='345':
            require(X==[[0,0,0]+r for r in json.loads((root/'tetra26.json').read_text())],'Lean core')
        result,calls=enumerate_core(X,S)
        require(result is None,'consistent core '+key)
        stats[key]={'points':len(X),'nodes':calls}
        neg.append(S)
    count=0
    for b in range(128):
        S=frozenset(i for i in range(7) if b>>i&1)
        feasible=any(S<=y for y in pos)
        impossible=any(X<=S for X in neg)
        require(feasible!=impossible,'ambiguous or uncovered pattern '+str(S))
        count+=feasible
    return dict(feasible=count,infeasible=128-count,charts=len(pos),cores=stats)
if __name__=='__main__':
    print(run(read('certificates/F7_real.json.gz')['vector']))
