"""Check the bridge census, or extract one graph and its packing.

--independent regenerates every graph, joins the colors, checks line-graph
walks, recomputes bridges and automorphism orders and compares BLISS labels.
The default checks the mass identities and computes sizes by adding the
side costs. Run verify_bridge.py to verify the optimality of all side costs.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import chain, islice
from math import factorial
from pathlib import Path
from bridge_mass import exact
from verify_bridge import sides
from verify_construct import validate

FILE = Path('results/bridges24.tsv')


def records():
    prev = (-1,-1,-1)
    with FILE.open('rb') as data:
        assert data.readline().split() == [b's',b'left',b'right',b'bridges',b'aut']
        for row in data:
            s,i,j,b,a = map(int,row.split())
            assert s in (5,7,9,11) and i>=0 and j>=0 and a>0 and b>=1
            assert (s,j,i)>prev
            prev = s,j,i
            yield s,i,j,b,a


def half(n, es, raw, index):
    size = (len(es)+3)//4
    buf = raw[index*size:(index+1)*size]
    assert len(buf)==size
    col = [(buf[k//4]>>(2*(k%4)))&3 for k in range(len(es))]
    assert es[0][0]==es[1][0]==0 and es[2][0]>0
    assert len(es)==(3*n-1)//2 and col[0]!=col[1] and max(col[:2])<3
    return es, col, 3-col[0]-col[1]


def join(s, left, right):
    x,c,p = left
    y,d,q = right
    es = x[:2]+[(0,s)]+x[2:]+[(u+s,v+s) for u,v in y]
    ds = [p+q-t if t in (p,q) else t for t in d]
    word = ''.join(map(str,c[:2]+[p]+c[2:]+ds))
    assert len(es)==36
    validate(24,es,word)
    return es,word


def bytes_for(n):
    return Path(f'results/h{n}.col').read_bytes()


def side_costs(n):
    # Independently add the numbers of two-bit units equal to 11.
    data=bytes_for(n)
    length=(3*n-1)//2
    step=(length+3)//4
    assert len(data)%step==0
    if length%4:
        assert all(x < (1 << (2*(length%4))) for x in data[step-1::step])
    digits=bytes((i & (i>>1) & 0x55).bit_count() for i in range(256))
    counts=data.translate(digits)
    return bytes(sum(counts[i:i+step]) for i in range(0,len(data),step))


def instances(rows):
    prev = idx = -1
    for s,i,j,b,a in rows:
        if s != prev:
            raw = bytes_for(s)
            left = [half(s,es,raw,k) for k,es in enumerate(sides(s))]
            right = enumerate(sides(24-s))
            raw = bytes_for(24-s)
            prev,idx = s,-1
        if idx != j:
            # Indices are increasing for a fixed split. There may be many
            # left sides for one right side. Keep just that right side.
            while idx < j:
                idx,es = next(right)
            assert idx==j
            r = half(24-s,es,raw,j)
        es,word = join(s,left[i],r)
        yield es,word,b,a


def graph6(es):
    data = bytearray(46)
    for u,v in es:
        i = v*(v-1)//2+u
        data[i//6] |= 32>>(i%6)
    return chr(24+63)+''.join(chr(c+63) for c in data)


def check(independent):
    n = 24
    target = exact(n)
    del target[0]
    fact = factorial(n)
    freq, mass, costs = Counter(),Counter(),Counter()
    by_size,cost_mass=Counter(),Counter()
    if independent:
        # Use the native graph object directly. The high-level wrapper
        # would allocate additional Python attributes at every permutation.
        from igraph._igraph import GraphBase
        seen = set()
        for es,word,b,a in instances(records()):
            g = GraphBase(n,es)
            assert g.is_simple() and g.is_connected() and g.degree()==[3]*n
            assert len(g.bridges()) == b
            assert g.count_isomorphisms_vf2(g)==a
            rep = g.permute_vertices(g.canonical_permutation())
            key = bytes(chain.from_iterable(sorted(rep.get_edgelist())))
            assert key not in seen
            seen.add(key)
            assert fact%a==0
            freq[b]+=1
            mass[b]+=fact//a
            size=word.count('3')
            costs[size]+=1
            by_size[b,size]+=1
            cost_mass[size]+=fact//a
            if len(seen)%100000==0 or len(seen)==10000:
                print('checked',len(seen),flush=True)
        print('Independent BLISS, VF2, bridges and joined colors verified.',flush=True)
    else:
        sizes={n:side_costs(n) for n in range(5,20,2)}
        for s,i,j,b,a in records():
            assert fact%a==0
            freq[b]+=1
            mass[b]+=fact//a
            size=sizes[s][i]+sizes[24-s][j]
            costs[size]+=1
            by_size[b,size]+=1
            cost_mass[size]+=fact//a
    assert dict(mass)==target
    assert sum(cost_mass.values())==sum(target.values())
    print('Counts by witness size',sorted(costs.items()))
    print('Labeled counts by witness size',sorted(cost_mass.items()))
    print('By (number of bridges, witness size)',sorted(by_size.items()))
    for b in sorted(freq):
        print('bridges',b,'classes',freq[b],'labeled',mass[b])
    print('All bridge-mass identities passed.',sum(freq.values()),'classes,',
          sum(mass.values()),'labeled graphs.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--independent',action='store_true')
    ap.add_argument('--extract',type=int,help='display graph6 and a packing for one zero-based row')
    args=ap.parse_args()
    if args.extract is None:
        check(args.independent)
    else:
        i=args.extract
        picked=list(islice(records(),i,i+1))
        if not picked:
            ap.error('row out of range')
        es,word,b,a=next(instances(picked))
        print(graph6(es),word)
        print('bridges',b,'automorphisms',a)
        print('fourth class size',word.count('3'))
        print('Special edges:',[e for e,c in zip(es,word) if c=='3'])
