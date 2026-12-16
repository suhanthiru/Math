"""Independent exact check for all one- and two-terminal restrictions of T8."""
from itertools import combinations
from pathlib import Path
from math import gcd
import gzip, json
from boxcheck import data
from verify import require, unpack

TERMINALS = "ABCDEFGHO"

def regions(T):
    return [frozenset(I) for r in range(1, len(T)+1) for I in combinations(T,r)]

def restricted(normal, drop):
    keep = [x for x in TERMINALS if x not in drop]
    purifier = keep[-1]
    coef = dict.fromkeys(regions(keep[:-1]),0)
    for I,a in zip(regions(TERMINALS[:-1]), normal, strict=True):
        J = I.intersection(keep)
        if purifier in J:
            J = frozenset(keep)-J
        if J:
            coef[J] += a
    return list(coef.values())

def run():
    q = json.loads(Path('records/T8.json').read_text())
    require(q == json.loads(Path('certificates/T8_tight.json').read_text())['q'],'T8')
    total = {}
    for r in (1,2):
        npoints = nedges = 0
        for drop in combinations(TERMINALS,r):
            name = ''.join(drop)
            v = restricted(q,drop)
            require(gcd(*v)==1,'primitive restriction')
            n,L,R = unpack(v)
            require(n==8-r,'dimension')
            path = Path('certificates/projections')/(name+'.bits.gz')
            if name=='H':
                require(v==json.loads(Path('records/hip.json').read_text())["V7'"],'H projection')
                path = Path('certificates/V7p.bits.gz')
            with gzip.open(path, 'rb') as f:
                steps = json.loads(f.readline())['steps']
            widths = [a for _,a in L]
            require(len(steps)==len(L) and all(type(s) is int and s>0 and w%s==0
                for s,w in zip(steps,widths,strict=True)), 'refinement')
            if r==2:
                require(all(s==1 for s in steps),'both sides must be unit')
            elif name!='B':
                require(steps==widths,'merged axes')
            # Every full merged input belongs to the grid before the retraction.
            # On the folded box, groups are exactly the classes of equal steps.
            T,stats = data(v,path,steps,steps,1)
            del T
            npoints += stats['points']
            nedges += stats['edges']
            print('isolate',name,'axes',len(L),stats,flush=True)
        total[r] = npoints,nedges
    print('projection totals',total,flush=True)
    return total

if __name__=='__main__':
    run()
