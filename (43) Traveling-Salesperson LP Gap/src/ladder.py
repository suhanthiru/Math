"""Exact closed-form witnesses for the non-three-unit-cut ladder family."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
from math import gcd
import json,argparse
from audit import check,require,feasible,walk_bound,star_data

def core(k):
    require(k>=4)
    # order of edges: both end-to-end links, all rungs, then two consecutive
    # rail edges for each step. Weights have denominator 2.
    return ([(j,k-1+j,2) for j in [0,k]]+
            [(i,i+k,1 if i in (0,k-1) else 2) for i in range(k)]+
            [(i+j,i+1+j,1) for i in range(k-1) for j in [0,k]])

def proof(k):
    x=core(k)
    L=k-3
    W=3*L+2
    costs=[L,L]+[0]*k+[1]*(2*k-2)
    rows=[]
    for a in range(2):
        # track a is single. i at step 0 starts on 1-a.
        rail=[1-a^(i%2) for i in range(k-1)]
        w=[1+(b!=a) for b in range(2)]+[1]*(k-1)+[int(rail[-1]!=a)]
        w+= [int(b==t) for t in rail for b in range(2)]
        rows.append((L,w))
    for i in range(k-1):
        w=[1,1]+[1 if j in (i,i+1) else 0 if j in (0,k-1) else 2 for j in range(k)]
        w+=[int(j!=i) for j in range(k-1) for side in range(2)]
        rows.append((1,w))
    masks=[]
    # Direct graph traversal and integer loads even when k is too large for enumeration.
    counts=[0]*len(x)
    for h,w in rows:
        require(len(w)==len(x))
        require(sum(a*b for a,b in zip(costs,w))==4*L+2,'price')
        adj=[[] for z in range(2*k)]
        for e,((i,j,t),b) in enumerate(zip(x,w)):
            require(b in (0,1,2) and (t<2 or b>0))
            counts[e]+=h*b
            adj[i]+=[j]*b;adj[j]+=[i]*b
        seen={0};todo=[0]
        for v in todo:
            require(len(adj[v])%2==0)
            for u in adj[v]:
                if u not in seen:seen.add(u);todo.append(u)
        require(len(seen)==2*k)
        masks.append([h,*[sum(1<<j for j,b in enumerate(w) if b==a) for a in [1,2]]])
    require(sum(h for h,w in rows)==W)
    require(all(2*c<=(4*L+2)*t for c,(i,j,t) in zip(counts,x)))
    return dict(n=2*k,x=x,den=2,force=True,costs=costs,minimum=4*L+2,
                ratio=str(Q(4*L+2,W)),walks=masks)

def longer(k,h1,h2):
    E=core(k);n=2*k;A=[]
    for (i,j,t),h in zip(E,[h1,h2]):
        path=[i,*range(n,n+h-1),j]
        A.extend((min(a,b),max(a,b),2) for a,b in zip(path,path[1:]))
        n+=h-1
    return n,A+E[2:],2

def checks(limit,outfile):
    with open(outfile,'w',encoding='ascii') as out:
        for k in range(4,limit+1):
            data=proof(k)
            if k<=9:
                check(data)
                out.write(json.dumps(data,separators=(',',':'))+'\n')
                print('PRICED',k,'rho',data['ratio'],'n',2*k,'terms',len(data['walks']),flush=True)
    print('ROW CONSTRUCTION',4,limit,'OK',flush=True)

def finite():
    from opt import worst,instance
    with open('cert/ladder_finite.jsonl','w') as f:
        for k in range(4,10):
            for a,b in [(1,1),(2,3),(3,3),(5,5),(7,8),(11,11),(17,17)]:
                n,E,d=longer(k,a,b)
                if n<=19 and (a,b) in [(1,1),(2,3),(3,3)]:
                    r=instance(n,E,d)
                    real=check(r)
                    r['origin']=[k,a,b]
                    f.write(json.dumps(r,separators=(',',':'))+'\n')
                else:
                    r=worst(n,E,d)
                    r.update(n=n,x=E,den=d)
                    walk_bound(r,star_data(n,E,d)[0])
                    real='-'
                z=Q(r['ratio'])
                L=k-3
                require(z<=1+Q(L,3*L+2))
                if min(a,b)>=2:
                    require(z>=1+Q(L,3*L+2)*(1-Q(2,min(a,b))))
                print('LENGTHS',k,a,b,'n',n,'ratio',z,'true',real,'eff',
                      1/(z-1)-3 if z>1 else 0,'costs',r['costs'] if a==11 else '',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--through',type=int,default=50)
    p.add_argument('--finite',action='store_true')
    a=p.parse_args()
    checks(a.through,'cert/ladder.jsonl')
    if a.finite:finite()
