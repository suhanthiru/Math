"""Check all entries produced by rank.rs independently of its solver and canonizer.

Run after the Rust generator. igraph supplies BLISS, VF2 and bridge detection.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
from pathlib import Path
import sys

from igraph._igraph import GraphBase
from check_unsat import model, read_graph
from mass import simple
from verify_construct import identify, validate


@lru_cache(None)
def all_graphs(n, d):
    """d of n labels have degree two, all other labels have degree three."""
    return comb(n, d) * simple(0, d, n-d) if 0 <= d <= n else 0


@lru_cache(None)
def connected(n, d):
    return all_graphs(n, d) - sum(
        comb(n-1, m-1) * connected(m, k) * all_graphs(n-m, d-k)
        for m in range(3, n) for k in range(min(d, m)+1))


def cheaper(n, edges, r):
    """Look for an ordinary partial three-coloring with at most r-1 holes."""
    if r <= 0 or len(edges) > 3*(n//2)+r-1:
        return False
    adj = [0]*n
    for i, (a, b) in enumerate(edges):
        adj[a] |= 1 << i
        adj[b] |= 1 << i
    line = [(adj[a] | adj[b]) ^ (1 << i) for i, (a, b) in enumerate(edges)]

    def visit(open_edges, colors, k):
        if not open_edges:
            return True
        # Select an uncolored edge with fewest available ordinary colors.
        q = open_edges
        best = 4
        while q:
            e = q & -q
            q ^= e
            neighbors = line[e.bit_length()-1]
            choices = [i for i, c in enumerate(colors) if not c & neighbors]
            if len(choices) < best:
                best, bit, allowed = len(choices), e, choices
                if not choices:
                    break
        for i in allowed:
            a = list(colors)
            a[i] |= bit
            if visit(open_edges ^ bit, a, k):
                return True
            if not colors[i]:
                break  # empty classes are interchangeable
        return k > 0 and visit(open_edges ^ bit, colors, k-1)

    return visit((1 << len(edges))-1, [0, 0, 0], r-1)


def key(g):
    n = g.vcount()
    c = g.permute_vertices(g.canonical_permutation())
    return n, bytes(n*x+y for x,y in sorted(c.get_edgelist()))


P = key(GraphBase(*model('petersen')))
T = key(GraphBase(*model('tietze')))
D = key(GraphBase(5, list(combinations(range(4), 2))[1:] + [(0,4), (1,4)]))
B = key(GraphBase(9, [e for e in model('petersen')[1] if 9 not in e]))


def classify(g, code):
    if g.vcount() == 1:
        return 0
    if code in (P, D):
        return 0
    if code in (T, B) or g.vcount() == g.ecount() or (
            g.vcount() == 7 and sorted(g.degree()) == [2]+6*[3]):
        return 1
    return 2


def expected(g, code):
    bridges = g.bridges()
    if not bridges:
        return classify(g, code)
    h = g.copy()
    h.delete_edges(bridges)
    def part(component):
        f = h.induced_subgraph(component)
        return classify(f, key(f))
    return min(2, sum(map(part, components(h))))


def components(g):
    parts = {}
    for i, c in enumerate(g.connected_components()):
        parts.setdefault(c, []).append(i)
    return parts.values()


def check(limit):
    exceptions = []
    totals = Counter()
    mass = Counter()
    counts = Counter()
    prev = None
    total = 0
    with Path(f'.cache/rank{limit}.tsv').open('rb') as f:
        for line in f:
            raw, a, word = line.decode('ascii').strip().split('\t')
            n, es = read_graph(raw.encode('ascii'))
            g = GraphBase(n, es)
            degrees = g.degree()
            assert 3 <= n <= limit and set(degrees) <= {2, 3}
            d = degrees.count(2)
            assert prev is None or (n,d) >= prev
            if (n,d) != prev:
                prev = n,d
                seen = set()
            code = key(g)
            assert code not in seen
            seen.add(code)
            aut = int(a)
            assert aut == g.count_isomorphisms_vf2(g) and factorial(n) % aut == 0
            mass[n,d] += factorial(n)//aut
            if word == 'UNSAT':
                exceptions.append(identify(n,es))
                r = 2
            else:
                r = validate(n,es,word)
            assert not cheaper(n,es,r), (raw, word)
            beta = len(es)-n+1
            assert min(2,beta-3*r) == expected(g,code), (raw, word, beta, r)
            totals[n] += 1
            total += 1
            counts[n, min(2,beta-3*r)] += 1
    for n in range(3,limit+1):
        for d in range(n+1):
            assert mass[n,d] == connected(n,d), (n,d,mass[n,d],connected(n,d))
        print(n,totals[n],'slack 0/1/>1',*(counts[n,k] for k in range(3)))
    assert exceptions == [name for name in ('petersen','tietze') if model(name)[0] <= limit]
    print(total,'connected simple graphs, degrees in {2,3}, including',exceptions)
    print('All masses, isomorphism classes, witnesses, lower bounds and slack cases verified.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    check(int(sys.argv[1]))
