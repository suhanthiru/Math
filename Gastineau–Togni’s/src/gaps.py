"""Check the four words and all local witnesses for the rooted theorem.

Generate placements before the two end-pair tests of the paper. Compute
line-graph distances by explicit walks. Read printed digits independently
and test all internal chords, switches and colors on the remaining spokes.
"""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import json
import re


def base(word):
    n = len(word)
    return ([(j,(j+1) % n) for j in range(n)] +
            [(n+j,n+(j+1) % 5) for j in range(5)] +
            [(j,n+int(c)) for j,c in enumerate(word) if c != '-'])


def separated(word):
    n = len(word)
    es = list(map(set,base(word)))
    line = [{b for b,f in enumerate(es) if not e.isdisjoint(f)} for e in es]
    for i in range(1,n-1):
        near = {i}
        for _ in range(3):
            near = set().union(*(line[j] for j in near))
        if any(j not in near for j in range(n,n+5)):
            return True
    return False


def representative(w):
    # Reversing D keeps its specified position 0 fixed.
    return min(''.join('-' if s == '-' else str((sign*int(s)+offset) % 5)
                       for s in order)
               for order in (w,w[0]+w[:0:-1]) for sign in (-1,1) for offset in range(5))


def enumerate_words():
    seen, out, orbits = Counter(), Counter(), Counter()
    for n in range(5,12,2):
        for k in range(2,6):
            for holes in combinations(range(2,n-1),k):
                if (holes[0],holes[-1]) != (2,n-2):
                    continue
                if any(y-x > 2 for x,y in zip(holes,holes[1:])):
                    continue
                for js in permutations(range(5),k):
                    mate = dict(zip(holes,js))
                    if any(i+1 in mate and (v-mate[i+1]) % 5 in (1,4)
                           for i,v in mate.items()):
                        continue
                    w = ''.join(str(mate.get(i,'-')) for i in range(n))
                    seen[n] += 1
                    if not separated(w):
                        orbits[representative(w)] += 1
                        out[n] += 1
    print('Gap words tested',sorted(seen.items()),'surviving',sorted(out.items()))
    print('Orbits',sorted(orbits.items()))
    return set(orbits)


def read_table():
    data = json.loads(Path('proofs/gaps.json').read_text())
    table = Path('paper/gaps.tex').read_text()
    rows = re.findall(r'\\texttt\{([-0-4]+)\} & ([\d,-]+) & ([\d,-]+) & ([01]) & '
                      r'\\texttt\{([0-3]+)\}',table)
    def parse(s):
        return [] if s == '--' else list(map(int,s.split(',')))
    assert [dict(word=w,chord=parse(c),switched=parse(s),root=int(r),colors=cols)
            for w,c,s,r,cols in rows] == data
    return data


def matchings(vs,n):
    if not vs:
        yield []
        return
    a,*tail = vs
    yield from matchings(tail,n)
    for b in tail:
        if (a < n) != (b < n) or b-a in (1,n-1 if a < n else 4):
            continue
        for m in matchings([z for z in tail if z != b],n):
            yield [(a,b)] + m


def audit():
    data = read_table()
    words = enumerate_words()
    assert words == {d['word'] for d in data}
    used, states = set(),0
    for w in sorted(words):
        n = len(w)
        g = base(w)
        degrees = Counter(x for e in g for x in e)
        loose = [v for v in range(n+5) if degrees[v] == 2]
        assert 0 in loose  # real spoke leading to the prescribed vertex
        for chords in matchings(loose[1:],n):
            outside = [v for v in loose if all(v not in e for e in chords)]
            right = [e for e in chords if e[0] >= n]
            assert len(right) <= 1
            swap = [[]]
            if n < 9 and not right:
                begin = 6 if n == 5 else 10
                assert begin in outside
                swap = [[begin]] + [[begin,v] for v in outside if v not in (0,begin)]
            for changed in swap:
                i, = [i for i,d in enumerate(data) if d['word'] == w
                      and d['chord'] == (list(right[0]) if right else [])
                      and d['switched'] == changed]
                used.add(i)
                states += 1
                d = data[i]
                colors = list(map(int,d['colors']))
                assert len(colors) == len(g)+len(right)
                assert colors.count(3) <= 1
                assert d['root'] in (0,1)
                occupied = [set() for _ in range(n+5)]
                for (u,v),a in list(zip(g+right,colors,strict=True)) + [
                        (e,0) for e in chords if e not in right]:
                    for t in (u,v):
                        assert a not in occupied[t]
                        occupied[t].add(a)
                for v in outside:
                    a = d['root'] if v == 0 else int(v in changed)
                    assert a not in occupied[v]
                    occupied[v].add(a)
                assert all(len(c) == 3 for c in occupied)
    assert used == set(range(len(data)))
    print('Verified',len(data),'printed certificates in',states,'boundary and chord cases.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    audit()
