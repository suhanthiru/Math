"""Check the seven resistance-four rows from the order-24 census.

Reconstruct the records on request. Check each stored graph independently
using only graph6, deletion of individual edges, small-component isomorphism
and counting. The proof of maximality in the census is in the paper.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path

from check_unsat import read_graph
from verify24 import graph6, instances, records, side_costs
from verify_construct import identify, validate

FILE = Path('proofs/extreme24.tsv')


def recreate():
    sizes = {n:side_costs(n) for n in range(5,20,2)}
    chosen = []
    for r,rec in enumerate(records()):
        s,i,j,_,_ = rec
        c = sizes[s][i]+sizes[24-s][j]
        assert 2<=c<=4
        if c==4:
            chosen.append((r,rec))
    assert len(chosen)==7
    data = ['row\tgraph6\tcolors']
    for (r,_),(es,c,_,_) in zip(chosen,instances(rec for _,rec in chosen),strict=True):
        data.append(f'{r}\t{graph6(es)}\t{c}')
    return ('\n'.join(data)+'\n').encode('ascii')


def components(n, edges):
    left = set(range(n))
    parts = []
    while left:
        c = {left.pop()}
        while True:
            old = len(c)
            for u,v in edges:
                if u in c or v in c:
                    c.update((u,v))
            if len(c)==old:
                break
        parts.append(sorted(c))
        left -= c
    return sorted(parts,key=len)


def inspect(n, edges, word):
    assert n==24 and len(edges)==36
    assert validate(n,edges,word)==4
    cut = {e for e in edges if len(components(n,set(edges)-{e}))>1}
    blocks = components(n,set(edges)-cut)
    orders = tuple(map(len,blocks))
    assert orders in ((5,5,5,9),(4,5,5,5,5),(1,3,5,5,5,5),(1,1,5,5,5,7))
    assert len(cut)==len(blocks)-1
    necessary = 0
    leaf_triangles = None
    for vs in blocks:
        k = len(vs)
        local = [(vs.index(x),vs.index(y)) for x,y in edges if x in vs and y in vs]
        degree = Counter(z for e in local for z in e)
        if k in (5,7):
            assert sorted(degree.values())==[2]+[3]*(k-1)
            assert len(local)>3*(k//2)
            necessary += 1
            if k==7:
                leaf_triangles = sum(all(e in local for e in combinations(t,2))
                                     for t in combinations(range(k),3))
        elif k==9:
            assert sorted(degree.values())==[2]*3+[3]*6
            assert identify(10,local+[(x,9) for x in range(k) if degree[x]==2])=='petersen'
            necessary += 1
        elif k in (3,4):
            assert sorted(degree.values())==[2]*k
        else:
            assert k==1 and not local
    assert necessary==4
    return orders,leaf_triangles


def check():
    result=set()
    header,*rows=FILE.read_bytes().splitlines()
    assert header.split()==[b'row',b'graph6',b'colors']
    assert len(rows)==7
    for row in rows:
        r,raw,colors=row.split()
        orders,t=inspect(*read_graph(raw),colors.decode())
        assert (orders,t) not in result
        result.add((orders,t))
        print(int(r),'orders',orders,'7-vertex triangle count',t)
    assert {t for _,t in result}=={None,0,1,2,3}
    print('All seven are distinct and each has resistance exactly four.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--regenerate',action='store_true',help='overwrite the seven graph6 records')
    ap.add_argument('--compare',action='store_true',help='match all seven to the census rows')
    args=ap.parse_args()
    if args.regenerate:
        FILE.write_bytes(recreate())
    elif args.compare:
        assert FILE.read_bytes()==recreate()
    check()
