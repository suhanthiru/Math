"""Find distributions on local even edge sets of a rooted 4-regular graph.

In a pair of complementary even subgraphs, singleton marginals are automatic.
The root represents the parent. Only internal edges may be doubled here.
"""
from itertools import combinations, product
from collections import defaultdict
import json,sys,time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from fractions import Fraction as Q
import igraph as ig

def incident(E):
    inc=[[] for _ in range(len(E)//2)]
    for i,(u,v) in enumerate(E):
        inc[u].append(i); inc[v].append(i)
    return inc

def space(E,p):
    """One representative per complementary pair in the binary cycle space."""
    n=len(E)//2
    inc=incident(E)
    order=[p]
    tree={}
    for v in order:
        for i in inc[v]:
            a,b=E[i]; u=a^b^v
            if u!=p and u not in tree:
                order.append(u); tree[u]=i
    assert len(order)==n
    chords=sorted(set(range(2*n))-set(tree.values()))
    basis=[]
    stars=[sum(1<<i for i in s) for s in inc]
    for j in chords[1:]:
        f=1<<j
        for v in reversed(order[1:]):
            if (f&stars[v]).bit_count()%2: f|=1<<tree[v]
        basis.append(f)
    f=0
    for j in range(1<<n):
        if j: f ^= basis[(j&-j).bit_length()-1]
        yield f

def state(f,star):
    """0,1,2 = the class of a 2-subset modulo complement, 3 = empty/full."""
    a,b,c,d=star
    if (f>>a ^ f>>b)&1: return 2 if (f>>a ^ f>>c)&1 else 1
    return 0 if (f>>a ^ f>>c)&1 else 3

def connectors(E,p,f):
    """List minimal sets to double to make (V-p,F-p) connected."""
    n=len(E)//2
    cc=list(range(n))
    def merge(c,u,v):
        a,b=c[u],c[v]
        return [a if k==b else k for k in c]
    for i,(u,v) in enumerate(E):
        if u!=p and v!=p and f>>i&1 and cc[u]!=cc[v]:
            cc=merge(cc,u,v)
    k=len(set(cc))-2
    if not k: return [()]
    links=[i for i,(u,v) in enumerate(E) if u!=p and v!=p and cc[u]!=cc[v]]
    if k==1: return [(i,) for i in links]
    ans=[]
    def visit(c,pos,add):
        if len(add)==k:
            ans.append(add);return
        for j in range(pos,len(links)-k+len(add)+1):
            i=links[j]; u,v=E[i]
            if c[u]!=c[v]: visit(merge(c,u,v),j+1,add+(i,))
    visit(cc,0,())
    return ans

def pairs(E,p, *, uniform=True):
    inc=incident(E)
    full=(1<<len(E))-1
    out=[]
    for f in space(E,p):
        S=tuple(state(f,star) for star in inc)
        if uniform and 3 in S[:p]+S[p+1:]: continue
        a=connectors(E,p,f)
        b=connectors(E,p,f^full)
        if a and b: out.append((f,S,a,b))
    return out

def target(heavy,t):
    return [Q(1,3)+(t if i==heavy else -t) for i in range(3)]+[t]

def matrix(E,p,F):
    # Each variable chooses a complementary pair, together with a completion
    # of each half. Product omitted in other formulations if needed.
    n=len(E)//2
    tags=[]; rows=[]; cols=[]; cost=[]
    for f,S,A,B in F:
        for a,b in product(A,B):
            idx=len(tags); tags.append((f,a,b))
            cost.append(len(a)+len(b))
            ids=[4*i+x for i,x in enumerate(S)]+[4*n+i for i in a+b]
            rows+=ids; cols+=[idx]*len(ids)
    M=coo_matrix((np.ones(len(cols)),(rows,cols)),shape=(4*n+len(E),len(tags))).tocsc()
    return tags, M, cost

def lp(M,cost,rhs,cap=True):
    n=len(rhs)
    return linprog(cost,A_eq=M[:n],b_eq=np.array(rhs,dtype=float),
                   A_ub=M[n:] if cap else None,b_ub=np.full(M.shape[0]-n,1/6) if cap else None,
                   method='highs-ds',options={'primal_feasibility_tolerance':1e-9})

def test(E,p):
    n=len(E)//2
    F=pairs(E,p)
    tags,M,cost=matrix(E,p,F)
    err=[]
    for h,t in [(0,0),(0,Q(1,6)),(1,Q(1,6)),(2,Q(1,6))]:
        rhs=sum([target(h,t) if i==p else target(0,0) for i in range(n)],[])
        r=lp(M,cost,rhs)
        if not r.success:
            r=lp(M,cost,rhs,False)
            err.append((h,str(t), 'cap' if r.success else 'factor'))
    return err

def orders(n):
    for line in Path(f"data/prime{n}.jsonl").read_text().splitlines():
        yield [tuple(e) for e in json.loads(line)]

def pivots(E):
    n=len(E)//2
    g=ig.Graph(n,E)
    group=g.get_automorphisms_vf2()
    return [i for i in range(n) if min(s[i] for s in group)==i]

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        ok=bad=0
        t=time.perf_counter()
        for j,E in enumerate(orders(n)):
            for p in pivots(E):
                err=test(E,p)
                if err:
                    if bad<10: print('fail',n,j,p,err,flush=True)
                    bad+=1
                else: ok+=1
        print('n',n,'ok',ok,'bad',bad,'sec',round(time.perf_counter()-t,2))
