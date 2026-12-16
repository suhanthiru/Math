"""Canonical prefixes of possibly different lengths. Include all ties as closed branches."""
from itertools import permutations, product
from functools import lru_cache
from collections import Counter

def key(prefix):
    def norm(rows):
        d={}
        return ','.join(''.join(str(d.setdefault(g,len(d))) for g in r) for r in rows)
    return min(norm(p) for p in permutations(prefix))

def rows(k):
    return tuple(k.split(',')) if ',' in k else tuple(k[i:i+2] for i in (0,2,4,6))

def children(k,i):
    a=rows(k)
    return sorted(set(key(a[:i]+(a[i]+g,)+a[i+1:]) for g in '0123456789' if g not in a[i]))

def refine(k,lengths):
    a=rows(k)
    return sorted(set(key(p) for p in product(*[
        [r+''.join(s) for s in permutations([g for g in '0123456789' if g not in r],l-len(r))]
        for r,l in zip(a,lengths)])))

if __name__=='__main__':
    import json
    from pathlib import Path
    count=json.loads(Path("census.json").read_text())
    work=[]
    for fam in ['01021345','01023145','01023045','01023445','01012345','01023454','01023443']:
        allk=refine(fam,[3,3,2,2])
        print(fam,len(allk),len(children(fam,0)))
        work.extend(allk)
    Path('pairwork.txt').write_text('\n'.join(work))
