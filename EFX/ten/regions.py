"""Coarsen the named top-two regions by all permutations of agents and goods.
The sorted tail in each name is deliberately forgotten for these coarser proofs.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations
from functools import lru_cache
import json, sys
from pathlib import Path

def normalize(rows):
    labels={}
    return ''.join(str(labels.setdefault(g,len(labels))) for r in rows for g in r)

def canon(rows):
    return min(normalize(p) for p in permutations(rows))

def census():
    counts=Counter()
    # For a fixed top-two label pair on agent zero, there are (90+2 choose 3)
    # multisets of ordered pairs on the three other agents.
    for tail in combinations_with_replacement(permutations(range(10),2),3):
        rows=((0,1),)+tail
        if len({a for a,b in rows})<4:
            counts[canon(rows)]+=1
    if sum(counts.values())!=64344 or counts["01023456"]!=6720:
        raise ValueError(counts)
    return dict(sorted(counts.items()))

def pairs(code):
    return [tuple(map(int,code[a:a+2])) for a in (0,2,4,6)]

if __name__=='__main__':
    counts=census()
    Path("census.json").write_text(json.dumps(counts,indent=2)+"\n")
    print(len(counts),"coarse families")
    for r,c in counts.items(): print(r,c)
    for top in range(1,4):
        group=[(r,c) for r,c in counts.items() if len(set(r[::2]))==top]
        print(top,len(group),sum(c for r,c in group))
