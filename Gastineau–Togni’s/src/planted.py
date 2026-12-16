"""Try to realize the tight case in the transfer lemma.

Start with a planted partial coloring of odd circuits D, C (color X),
L (color Y), possibly another Y circuit. Two consecutive positions of L
meet D and C at distinct centers. D has a link to C two positions away.
Complete the unassigned spokes in same-color pairs, allowing one dangling
Y incidence if necessary. Counterexamples to minimum size are reused
across different completions. This is a diagnostic search only.
"""
from itertools import combinations
from collections import defaultdict
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc
import networkx as nx
import sys
import json

X,Y,Z = 0,1,2
def pair(x,y):
    return (x,y) if x<y else (y,x)

def skeleton(lengths, k):
    fixed = {}
    ports = [set(),set(),set()]
    base, pos = 0,[]
    for i,n in enumerate(lengths):
        pos.append(base)
        t = X if i < 2 else Y
        a,b = [u for u in range(3) if u != t]
        ports[t].update(range(base,base+n))
        for j in range(n):
            fixed[pair(base+j,base+(j+1)%n)] = 3 if j==0 else (a if j%2 else b)
        base += n
    z,w = base,base+1
    def connect(u,v,c,external=False):
        fixed[pair(u,v)] = c
        ports[c].remove(u)
        if not external:
            ports[c].remove(v)
    connect(0,z,X,True)
    connect(pos[1],w,X,True)
    connect(pos[2],z,Y,True)
    connect(pos[2]+1,w,Y,True)
    # On D use the second position after position zero. Reflection
    # allows restricting the other end to half of C in an outer loop.
    ports[Z].update([z,w])
    base += 2
    for s in ports:
        s.update(range(base,base+k))
    base += k
    if len(ports[Y])%2:
        ports[Y].add(base)
        base += 1
    return fixed,ports,pos,base


def improve(g,n,k,fixed,alter):
    """An unrestricted partial coloring with at most k defects."""
    pool=IDPool()
    domains={e:[pool.id() for _ in range(4)] for e in g}
    inc=defaultdict(list)
    with Solver(name='g4') as t:
        holes=[]
        for e,d in domains.items():
            t.add_clause(d)
            for a,b in combinations(d,2):
                t.add_clause([-a,-b])
            for x in e:
                inc[x].append(e)
            holes.append(d[3])
        for x,es in inc.items():
            for e,f in combinations(es,2):
                for c in range(3):
                    t.add_clause([-domains[e][c],-domains[f][c]])
        # Trying no defects on the flexible edges first often gives
        # a stronger cut. The unrestricted solve decides feasibility.
        t.append_formula(CardEnc.atmost(holes,bound=k,vpool=pool).clauses)
        unchanging = [-domains[e][3] for e in g if e not in fixed]
        if not t.solve(assumptions=unchanging) and not t.solve():
            return None
        s=set(t.get_model())
        return {e:next(i for i,a in enumerate(d) if a in s)
                for e,d in domains.items()}


def search(lengths,k,limit=5000):
    fixed,ports,pos,n=skeleton(lengths,k)
    pool=IDPool()
    candidates={}
    at=defaultdict(list)
    double=defaultdict(list)
    with Solver(name='g4') as t:
        for c,p in enumerate(ports):
            for u in sorted(p):
                at[c,u]
            for u,v in combinations(sorted(p),2):
                if (u,v) in fixed:
                    continue
                i=pool.id()
                candidates[i]=(c,(u,v))
                at[c,u].append(i)
                at[c,v].append(i)
                double[u,v].append(i)
        for s in at.values():
            t.add_clause(s)
        for s in [*at.values(),*double.values()]:
            for a,b in combinations(s,2):
                t.add_clause([-a,-b])
        t.add_clause([i for i,(c,(u,v)) in candidates.items()
                      if c==X and u==2 and pos[1]+2<=v<=pos[1]+lengths[1]//2])
        # The local adjacency rules are necessary even before optimization.
        for i,(c,(u,v)) in candidates.items():
            if c==X and (u==1 or u==lengths[0]-1 or
                         v in (pos[1]+1,pos[2]-1) or u in (pos[1]+1,pos[2]-1)):
                if u<pos[1]<=v<pos[2]:
                    t.add_clause([-i])
        for i,j in combinations(candidates,2):
            c,(u,v) = candidates[i]
            d,(a,b) = candidates[j]
            if c==d and ((pair(u,a) in fixed and pair(v,b) in fixed) or
                         (pair(u,b) in fixed and pair(v,a) in fixed)):
                if all(x<pos[2] for x in (u,v,a,b)) and u<pos[1]<=v and a<pos[1]<=b:
                    t.add_clause([-i,-j])
        for count in range(limit):
            if not t.solve():
                return count,'exhausted'
            yes=set(t.get_model())
            links={e:c for i,(c,e) in candidates.items() if i in yes}
            g=fixed|links
            alt=improve(g,n,len(lengths)-1,fixed,links)
            if alt is None:
                h=nx.Graph()
                h.add_nodes_from(range(n))
                h.add_edges_from(g)
                print('realized',lengths,k,n, nx.is_connected(h),nx.to_graph6_bytes(h,header=False))
                print(sorted(g.items()))
                with open('proofs/planted.json','w') as fh:
                    json.dump(dict(lengths=lengths,extra=k,order=n,
                              edges=sorted(g),colors=[g[e] for e in sorted(g)]),fh)
                return count,'realized'
            # Any other matching of like recolored incidences admits
            # this same improvement, with exactly the same defect count.
            val={}
            for e,c in links.items():
                for u in e:
                    val[c,u]=alt[e]
            t.add_clause([i for i,(c,(u,v)) in candidates.items() if val[c,u]!=val[c,v]])
        return limit,'limit'


if __name__=='__main__':
    budget=int(sys.argv[1]) if len(sys.argv)>1 else 600
    for k in range(0,10,2):
        for lens in [(5,5,5),(5,5,7),(7,5,5),(5,7,5),(7,7,5),(7,7,7),
                     (5,5,5,5),(5,7,5,5),(7,5,5,5),(7,7,5,5),(7,7,7,5)]:
            count,status=search(lens,k,budget)
            print(lens,k,count,status,flush=True)
            if status=='realized':
                sys.exit(0)
