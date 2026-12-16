"""Check the geometry of the ledger without choosing a canonical cycle.

Only finite sets of names are used here. The two record checkers bind
those names to actual data and verify the contents. This file can also
check the proposed inventory before any refutations have been generated.
"""
import argparse
from collections import Counter,defaultdict
from itertools import product, permutations
from math import prod
from pathlib import Path

N=tuple(range(4))
PERMS=tuple(permutations(N))
PARENTS=tuple(product(*[tuple(i for i in N if i!=j) for j in N]))
ROOT=Path(__file__).resolve().parent

def need(q,whence):
    if not q:raise ValueError(whence)

def raw_names():
    # Independent generation for the layout-only test. Use orbits on labelled
    # incoming comparisons, and choose one representative per orbit.
    for s in product(range(1,7),repeat=4):
        if sum(s)>9 or tuple(sorted(s))!=s:continue
        if sum(s)<9 or s[1]==1:
            yield 'T'+''.join(map(str,s))+'sxxxx'
            continue
        for n in (2,3,4):
            for y in sorted(set(permutations(s))):
                if tuple(sorted(y[n:]))!=y[n:]:continue
                for r in product(*(range(k) for k in y[:n])):
                    pairs=tuple(zip(y,r))
                    if any(pairs[t:]+pairs[:t]<pairs for t in range(1,n)):continue
                    yield 'T'+''.join(map(str,y))+'s'+''.join(map(str,r))+'x'*(4-n)

def templates(codes):
    # Index all labelings of every available certificate. An early template
    # records no arrows. A marked one prescribes precisely its cycle arrows.
    by_width=defaultdict(dict)
    for key in codes:
        need(len(key)==10 and key[0]=='T' and key[5]=='s',key)
        sizes=tuple(map(int,key[1:5]))
        tags=tuple(map(int,key[6:].rstrip('x')))
        n=len(tags)
        need(key[6+n:]=='x'*(4-n) and n!=1,key)
        need(min(sizes)>=1 and sum(sizes)<=9,key)
        need(not n or sum(sizes)==9,key)
        need(all(t<s for t,s in zip(tags,sizes)),key)
        for f in PERMS:
            w=tuple(sizes[f.index(i)] for i in N)
            pattern=tuple(sorted((f[j],f[(j-1)%n],tags[j]) for j in range(n)))
            old=by_width[w].setdefault(pattern,key)
            need(old==key,('duplicate orbit',old,key))
    return by_width

def census(codes):
    need(len(codes)==len(set(codes)),'repeated label')
    width=templates(codes)
    ct=Counter()
    indispensable=Counter()
    matches=Counter()
    for s in product(range(1,7),repeat=4):
        if sum(s)>9:continue
        ct['ordered sizes']+=1
        layout=width[s]
        need(layout,('missing size',s))
        ct['raw vectors']+=prod(s)*len(PARENTS)
        if () in layout:
            ct['preliminary vectors']+=prod(s)*len(PARENTS)
            indispensable[layout[()]]+=prod(s)*len(PARENTS)
            continue
        ct['remaining sizes']+=1
        for p in PARENTS:
            # No cycle extraction. Filter all candidate relabelings by
            # the equalities they request on the four predecessors.
            eligible=[(t,k) for t,k in layout.items() if all(p[j]==i for j,i,_ in t)]
            for tags in product(*(range(k) for k in s)):
                use={k for t,k in eligible if all(tags[j]==q for j,i,q in t)}
                need(use,('uncovered',(s,p,tags)))
                matches[len(use)]+=1
                if len(use)==1:indispensable[next(iter(use))]+=1
                ct['marked vectors']+=1
    print(dict(ct))
    print('Marked vectors by number of distinct usable codes',dict(matches))
    print('Codes necessary in this unrestricted combinatorial test',len(indispensable))
    need((ct['ordered sizes'],ct['remaining sizes'],ct['raw vectors'],
          ct['marked vectors'])==(126,28,104247,40824),'wrong range')
    need(set(indispensable)==set(codes),'some code never required')
    print('PASS. Every raw vector is covered.')
    return ct

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--layout-only',action='store_true',
                   help='Check the proposed layout, ignoring the proof directories.')
    a=p.parse_args()
    planned=sorted(raw_names())
    need(len(planned)==275,'inventory count')
    if a.layout_only:
        print('Layout test. No proof data was used.')
        census(planned)
    else:
        paths=[p for folder in ['preliminary','direct','certified']
               for p in (ROOT/folder).glob('*.json.gz')]
        names=sorted(p.name.removesuffix('.json.gz') for p in paths)
        need(names==planned,('inventory differs',set(planned)^set(names)))
        print('Testing actual filenames. Run the record checkers separately.')
        census(names)
