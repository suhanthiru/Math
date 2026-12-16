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


def make(k,backend='g42',limit=180000):
    import gzip
    from emit import compact_lines
    from check_bottom import check
    s,f=setup(k,7,k>3)
    print('base',len(s.cs),len(f.variables),flush=True)
    steps=drup(s.cs,len(f.variables),backend,limit)
    obj={'bottom':k,'lines':compact_lines(s,f,steps)}
    Path('corollaries').mkdir(exist_ok=True)
    dest=Path(f'corollaries/bottom{k}.json.gz')
    dest.write_bytes(gzip.compress(json.dumps(obj,separators=(',',':')).encode('ascii'),6,mtime=0))
    check(dest)

if __name__=='__main__':
    for arg in sys.argv[1:] or ['3']:make(int(arg))
