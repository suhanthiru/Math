"""Search for a short solver-free certificate for a common bottom block."""
from pathlib import Path
import json,sys,time,os
from emit import Clauses,Formula,drup,symbol
from check_sat import Solver,I,subsets
from itertools import permutations,product
from collections import Counter,defaultdict

def candidate(s,f,p,q):
    x=[(1<<p[i])+sum(16<<g for g,j in enumerate(q) if j==i) for i in I]
    s.tag=('menu',''.join(map(str,tuple(p.index(i) for i in I)+tuple(q))))
    c=[]
    for i in I:
        if x[i]!=1<<i:c.append(f.gt(i,1<<i,x[i]))
        for j in I:
            if j==i:continue
            for h in subsets[x[j]&~15]:
                c.append(f.gt(i,x[j]^h,x[i]))
    f.add(*c)
def setup(k,mode=7,all_assignments=False):
    s=Clauses()
    f=Formula(s,[[] for _ in I])
    for i in I:
        for j in range(i):f.add(f.gt(i,1<<i,1<<j))
    for g in range(k-1):f.add(f.gt(0,16<<g,32<<g))
    if all_assignments:
        menus=product(permutations(I),product(I,repeat=k))
    else:
        menus=json.loads(Path(f'cores/bottom_4_{k}.json').read_text())['menu']
    for p,q in menus:candidate(s,f,p,q)
    s.tag='A'
    bundles=[(1<<j)+16*g for g in range(1<<k) for j in I]
    for i in I:
        for a,b,c in permutations(bundles,3):
            if a==min(a,b,c):
                f.add(f.gt(i,a,b),f.gt(i,b,c),f.gt(i,c,a))
    f.axioms(mode)
    return s,f

if __name__=='__main__':
    k=int(sys.argv[1]) if len(sys.argv)>1 else 3
    s,f=setup(k,7,k>3)
    print('base',len(s.cs),len(f.variables))
    with Solver(name='m22',bootstrap_with=s.cs) as solver:
        solver.conf_budget(100000)
        r=solver.solve_limited()
        print('SAT',r,'stats',solver.accum_stats())
