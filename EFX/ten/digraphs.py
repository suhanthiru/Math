"""Classify directed graphs of required non-envy comparisons for six goods."""
import itertools,json,argparse,sys
from pathlib import Path
from collections import Counter
from functools import lru_cache
vertices=range(4)
possible=list(itertools.permutations(vertices,2))
perm=list(itertools.permutations(vertices))
def code(edges):
    return ','.join('ABCD'[a]+'ABCD'[b] for a,b in sorted(edges))
def labels(d):
    return frozenset(map(tuple,d['arcs']))
@lru_cache(None)
def orbit(edges):
    return set(frozenset((p[a],p[b]) for a,b in edges) for p in perm)
@lru_cache(None)
def rep(edges):
    return min(orbit(edges),key=code)
def graphs():
    return set(rep(frozenset(possible[j] for j in range(12) if mask&(1<<j))) for mask in range(4096))
def load(folder,policy):
    yes,no={},{}
    for path in Path(folder).glob(policy+'_*.json'):
        d=json.loads(path.read_text())
        if d['policy']!=policy:raise ValueError(path)
        (yes if 'menu' in d else no)[rep(labels(d))]=path
    return yes,no
def is_sub(g,h):
    return len(g)<=len(h) and any(p<=h for p in orbit(g))
def cases(graphs,yes,no):
    results={}
    for g in graphs:
        holds=next((y for y in yes if is_sub(g,y)),None)
        fails=next((n for n in no if is_sub(n,g)),None)
        if holds is not None and fails is not None:raise ValueError(('conflict',code(g),code(holds),code(fails)))
        results[g]=1 if holds is not None else -1 if fails is not None else 0
    return results
def boundary(results):
    pos=[g for g,v in results.items() if v==1]
    neg=[g for g,v in results.items() if v==-1]
    return sorted((g for g in pos if not any(is_sub(g,h) for h in pos if h!=g)),key=code),sorted((g for g in neg if not any(is_sub(h,g) for h in neg if h!=g)),key=code)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=Path('priv'));p.add_argument('--policy',default='full',choices=['full','min'])
    p.add_argument('--seconds',type=int,default=100);p.add_argument('--solve',action='store_true')
    a=p.parse_args()
    allg=graphs()
    skip=set()
    while True:
        y,n=load(a.out,a.policy)
        r=cases(allg,y,n)
        print(a.policy,Counter(r.values()),flush=True)
        free=[g for g,v in r.items() if not v and g not in skip and g]
        if not a.solve or not free:break
        def score(g):
            u=sum(is_sub(g,h) for h in free);d=sum(is_sub(h,g) for h in free)
            return (-min(u,d),-max(u,d),len(g),code(g))
        chosen=min(free,key=score)
        from privilege import attempt
        attempt(code(chosen),a.policy,a.out,a.seconds)
        skip.add(chosen)
    print('Maximal yes, minimal no')
    for z in boundary(r):print([code(g) for g in z])
    print('pending',sorted(code(g) for g,v in r.items() if v==0)[:50])
if __name__=='__main__':main()
