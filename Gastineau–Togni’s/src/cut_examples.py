"""Sharp cuts in three-edge-connected cubic graphs of girth at least five.

Each leaf of a trivalent tree becomes a Petersen graph minus a vertex.
One vertex in each copy expands into the Heawood graph minus a vertex,
so that the specified cut is a matching. See the manuscript for the
block lower bound and the connectivity proof.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from construct import construct
from glue import glue

DATA = Path('proofs/cut_examples.json')


def tree(m):
    edges = [(0,1,0)]
    for i in range(2,m):
        a,b,c = edges.pop()
        node = 1-i
        edges.extend([(a,node,c),(node,b,(c+1)%3),(node,i,(c+2)%3)])
    return edges


def instance(k,stats=None):
    if k < 4:
        raise ValueError('k must be at least four')
    m = k//2
    arms = tree(m)
    branch = {x:c for a,b,c in arms for x in (a,b) if x>=0}
    side = []
    colors = {}
    def new(left):
        side.append(int(left))
        return len(side)-1
    def add(x,y,c):
        p = min(x,y),max(x,y)
        assert x != y and p not in colors
        assert (c==3) == (side[x] != side[y])
        colors[p] = str(c)

    root = {x:new(True) for x in range(2-m,0)}
    rings = []
    for i in range(m):
        odd = k%2 and i==0
        expand = 0 if odd else 6
        block = {v:new(v==6) for v in range(9) if v != expand}
        # Lines and points in the order L_1,...,L_6,R_0,...,R_6.
        lines = {j:new(True) for j in range(1,7)}
        pts = [new(True) for j in range(7)]
        d = (branch[i]+int(odd))%3
        for a,u in lines.items():
            for c,step in enumerate([0,1,3]):
                add(u,pts[(a+step)%7],(d+c)%3)
        root[i] = block[6] if odd else pts[0]
        rings.append((block[7],block[8]))
        # The two off-hexagon ports miss 0 in the second shore.
        for a,c in enumerate([0,1,0,2,0,2]):
            b=(a+1)%6
            if odd and a==0:
                add(pts[1],block[b],3)
            elif odd and b==0:
                add(block[a],pts[3],3)
            else:
                add(block[a],block[b],c)
        for a,c in zip([1,2,4,5],[2,2,1,1],strict=True):
            add(block[a],block[6+a%3],c)
        if odd:
            add(block[6],pts[0],d)
            add(block[6],block[3],3)
        else:
            add(pts[1],block[0],3)
            add(pts[3],block[3],3)
    for u,v,c in arms:
        add(root[u],root[v],c)
    for i in range(m):
        add(rings[i][1],rings[(i+1)%m][0],0)
    es = sorted(colors)
    left = [i for i,b in enumerate(side) if b]
    word = ''.join(colors[e] for e in es)
    partial = glue(len(side),es,word,left,stats)
    packed = construct(len(side),es,partial)
    return dict(k=k,side=''.join(map(str,side)),edges=es,
                shores=word,combined=partial,packing=packed)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args = ap.parse_args()
    stats = Counter()
    rows = [instance(k,stats) for k in [*range(4,22),32,33,64,65,128,129]]
    data = json.dumps(rows,separators=(',',':'))+'\n'
    if args.write:
        DATA.write_text(data,encoding='ascii',newline='\n')
    else:
        assert data == DATA.read_text(encoding='ascii')
    print(len(rows),'examples, largest order',len(rows[-1]['side']),sorted(stats.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
