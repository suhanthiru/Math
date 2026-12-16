"""Small-graph implementation and exact tests of the arbitrary-pairing lemma.

The paper has a polynomial-size version using marginal support reduction.
Here we retain the entire product distribution for testing connectivity,
including its nonlocal correlations. Auxiliary even sets use the simplest
three equal-weight choice when possible. Fractions are scaled to integers.
"""
from pathlib import Path
import random,json,argparse,sys,gzip,time
from collections import Counter,defaultdict
from itertools import combinations,product
from functools import reduce
from fractions import Fraction as Q
from math import gcd,lcm
from weighted_forest import solve,check,require,count,indices

def paired(n,E,V):
    P=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E):
        P[a].append(i);P[b].append(i)
    require(len(E)==2*n and all(len(row)==4 for row in P))
    out=[]
    for i,row in enumerate(P):
        a,b=row[0],row.pop(V[i]+1)
        _,c,d=row
        out.append({a:b,b:a,c:d,d:c})
    return out

def circuits(n,E,P):
    T=set(range(2*n));D=[]
    while T:
        e=min(T);v=E[e][0];first=(v,e)
        path=[]
        while True:
            require(e in T)
            T.remove(e);path.append((v,e))
            v^=E[e][0]^E[e][1]
            e=P[v][e]
            if (v,e)==first:break
        D.append(path)
    return D

def chord_info(D):
    repeated=set();neighbors=defaultdict(set)
    for C in D:
        pos=defaultdict(list)
        for i,(v,e) in enumerate(C):pos[v].append(i)
        for v,a in pos.items():
            if len(a)==1:continue
            require(len(a)==2)
            repeated.add(v)
            for u,b in pos.items():
                if len(b)==2 and (a[0]<b[0]<a[1]) != (a[0]<b[1]<a[1]):
                    neighbors[v].add(u)
    return repeated,neighbors

def auxiliary(n,D,dummy):
    circles=[[v for v,e in C] for C in D]
    for v in sorted(dummy):
        h,=[i for i,C in enumerate(circles) if C.count(v)==2]
        C=circles.pop(h);a,b=[i for i,x in enumerate(C) if x==v]
        circles.extend([C[a:b],C[b:]+C[:a]])
    visits=[[] for _ in range(n)]
    for j,C in enumerate(circles):
        require(len(C)>=3)
        for v in C:visits[v].append(j)
    links=[(u,v,j) for j,(u,v) in enumerate(visits) if u!=v]
    return len(circles),links

def even_aux(r,links,dummy,rng):
    if not links:return Counter({0:1})
    # Generate every even set of this small multigraph by F2 elimination.
    elim={};rows=[0]
    for u,v,j in links:
        col=(1<<u)^(1<<v);s=1<<j
        while col:
            z=col.bit_length()
            if z not in elim:elim[z]=col,s;break
            k,t=elim[z];col^=k;s^=t
        if not col:rows+= [s^w for w in rows]
    require(len(elim)==r-1)
    rng.shuffle(rows)
    allbits=sum(1<<j for u,v,j in links)
    need=allbits^sum(1<<j for j in dummy)
    for x in rows:
        for y in rows:
            if (x|y)==allbits:return Counter(z&need for z in [x,y,x^y])
    import numpy as np
    from scipy.optimize import linprog
    M=np.array([[1]*len(rows)]+[[(s>>j)&1 for s in rows] for u,v,j in links])
    res=linprog(np.zeros(len(rows)),A_eq=M,b_eq=[3]+[2]*len(links),method='highs-ds')
    require(res.success)
    q=[Q(float(x)).limit_denominator(1000000) for x in res.x]
    d=lcm(*(x.denominator for x in q))
    out=Counter()
    for s,h in zip(rows,q):
        if h:out[s&need]+=int(h*d)
    return out

def grouping(neighbors,rng):
    edges=[(i,j) for i in neighbors for j in neighbors[i] if i<j]
    rng.shuffle(edges)
    deg=Counter(x for e in edges for x in e);H=defaultdict(set)
    for i,j in edges:
        if min(deg[i],deg[j])>1:deg[i]-=1;deg[j]-=1
        else:H[i].add(j);H[j].add(i)
    done=set()
    for i in sorted(H,key=lambda x:-len(H[x])):
        if i in done:continue
        A=sorted(H[i]);done.update(A+[i])
        require(all(len(H[j])==1 for j in A))
        while len(A)>=3:
            pair=next(((u,v) for u,v in combinations(A,2) if v in neighbors[u]),None)
            if pair is None:break
            u,v=pair;A.remove(u);A.remove(v)
            yield False,u,[v]
        yield len(A)==2 and A[1] in neighbors[A[0]],i,A

def star(center,leaves):
    x=1<<center;k=len(leaves)
    for a in range(1<<k):
        t=sum(1<<leaves[j] for j in indices(a))
        yield t,2**k
        yield x|t,2*3**a.bit_count()
def triangle(center,leaves):
    a,b,c=[1<<x for x in [center,*leaves]]
    return [(a,1),(b,1),(c,1),(a|b,2),(a|c,2),(b|c,2),(a|b|c,3)]

def convolve(P,Q):
    items=list(Q);out=Counter()
    for v,w in P.items():
        for t,y in items:out[v^t]+=w*y
    return out
def sampler(n,E,V,rng):
    D=circuits(n,E,paired(n,E,V))
    repeated,N=chord_info(D)
    dummy={v for v in repeated if not N[v]}
    r,L=auxiliary(n,D,dummy)
    P=even_aux(r,L,dummy,rng)
    status=Counter(circuits=len(D),distinct=n-len(repeated),dummy=len(dummy))
    for v in dummy:P=convolve(P,[(0,1),(1<<v,2)])
    for tri,h,A in grouping(N,rng):
        status['triangle' if tri else 'star']+=1
        P=convolve(P,triangle(h,A) if tri else star(h,A))
    require(all(sum(v>>j&1 and w or 0 for v,w in P.items())*3==sum(P.values())*2 for j in range(n)))
    R=Counter()
    for v,w in P.items():
        f=0
        for C in D:
            h=0
            for u,e in C:
                h^=(v>>u)&1
                f|=h<<e
            require(not h)
        R[f]+=w
    for C in D:
        R=convolve(R,[(0,1),(sum(1<<e for u,e in C),1)])
    g=reduce(gcd,R.values());d=sum(R.values())//g
    a=12//gcd(12,d)
    return Counter({s:w//g*a for s,w in R.items()}),status

def audit(n,E,V,P,certificate):
    require(len(V)==n and all(v in range(3) for v in V))
    require(len(E)==2*n and len(set(map(tuple,E)))==len(E))
    W=sum(P.values());mask=(1<<len(E))-1
    require(W>0 and W%12==0 and all(P[mask^m]==w for m,w in P.items()))
    for v in range(n):
        star=[i for i,e in enumerate(E) if v in e]
        require(len(star)==4)
        S=sum(1<<e for e in star)
        H=Counter()
        for f,w in P.items():H[f&S]+=w
        require(all(f.bit_count()%2==0 for f in H) and 12*H[0]<=W)
        for j,k in enumerate(star[1:]):
            diff=sum(w for f,w in H.items() if (f>>k^f>>star[0])&1)
            require(3*diff<=2*W and (j!=V[v] or 3*diff==2*W))
    return check(n,E,P,[W//12]*len(E),certificate)

def trial(n,E,V,rng):
    law,stats=sampler(n,E,V,rng)
    W=sum(law.values())
    res=solve(n,E,law,[W//12]*len(E))
    ok=audit(n,E,V,law,res)
    return ok,dict(n=n,E=E,V=V,law=list(law.items()),certificate=res,stats=stats)
def run(a):
    from random import Random
    rng=Random(a.seed);total=Counter();stats=Counter()
    keep={};paths={}
    for n in a.orders:
        with open(f'data/prime{n}.jsonl') as f:paths[n]=[json.loads(s) for s in f]
    start=time.perf_counter()
    for j in range(a.trials):
        n=rng.choice(a.orders)
        E=rng.choice(paths[n])
        V=[rng.randrange(3) for _ in range(n)]
        ok,r=trial(n,E,V,rng)
        total[ok]+=1;stats.update(r['stats'])
        if not ok and total[False]<=3:print('RANK_FAILURE',j,n,E,V,r['certificate'],flush=True)
        if not ok or len(keep)<5:keep[j]=r
        if (j+1)%50==0:
            print('PARITY',j+1,dict(total),dict(stats),'seconds',round(time.perf_counter()-start,2),flush=True)
    with open(a.output,'wb') as g,gzip.GzipFile(fileobj=g,filename='',mtime=0,mode='wb') as f:
        for r in keep.values():
            f.write((json.dumps(r,separators=(',',':'))+'\n').encode('ascii'))
    print('SAMPLER',a.trials,dict(total),dict(stats),flush=True)

def review(path):
    total=Counter()
    with gzip.open(path,'rt') as f:
        for line in f:
            r=json.loads(line)
            P=Counter(dict(r['law']));require(len(P)==len(r['law']))
            total[audit(r['n'],r['E'],r['V'],P,r['certificate'])]+=1
    print('PARITY_CHECK',dict(total),flush=True)
if __name__=='__main__':
    t=argparse.ArgumentParser()
    t.add_argument('--orders',type=int,nargs='+',default=list(range(5,14)))
    t.add_argument('--seed',type=int,default=593711)
    t.add_argument('--trials',type=int,default=400)
    t.add_argument('--output',default='cert/parity.jsonl.gz')
    t.add_argument('--check',action='store_true')
    a=t.parse_args()
    if not a.check:run(a)
    review(a.output)
