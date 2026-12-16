"""Independent lower bounds on the resistance of the cubic and side catalogs.

Enumerate perfect or near-perfect matchings, never partial three-colorings.
If m-(r-1)>3*(floor(n/2)-1), any better coloring has a largest color
class of size floor(n/2). Removing that class leaves maximum degree two,
except possibly at one vertex. Two colors on paths and cycles require
a deletion on each odd cycle. See the verification section of the paper.
"""
from collections import Counter
from pathlib import Path
from check_unsat import read_graph
from verify_construct import identify, validate


def lower(n, edges, cost):
    """Prove no unrestricted deletion of cost less than cost suffices.

    Returns the number of maximum-size matching leaves checked. The input
    graph has already been independently verified to be simple subcubic.
    """
    m = len(edges)
    if m-3*(n//2) >= cost:
        return 0
    assert 0 < cost <= 3
    assert m-(cost-1) > 3*(n//2-1)

    # adj always describes the complement of the matching so far.
    adj = [0]*n
    for u,v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    full = (1 << n)-1
    leaves = 0

    def enough_odd_cycles(k):
        if k <= 0:
            return True
        unseen = full
        while unseen:
            todo = unseen & -unseen
            size, cycle = 0, True
            while todo:
                bit = todo & -todo
                unseen ^= bit
                size += 1
                row = adj[bit.bit_length()-1]
                cycle &= row.bit_count() == 2
                todo = (todo | row) & unseen
            if cycle and size % 2:
                k -= 1
                if k == 0:
                    return True
        return False

    def check(v):
        nonlocal leaves
        leaves += 1
        if v is None or adj[v].bit_count() <= 2:
            assert enough_odd_cycles(cost)
            return
        row = adj[v]
        # Every two-colorable remainder must omit an edge at v.
        while row:
            bit = row & -row
            row ^= bit
            u = bit.bit_length()-1
            adj[v] ^= bit
            adj[u] ^= 1 << v
            assert enough_odd_cycles(cost-1)
            adj[v] ^= bit
            adj[u] ^= 1 << v

    def search(waiting, missed):
        if waiting == 0:
            check(missed)
            return
        first = waiting & -waiting
        u = first.bit_length()-1
        row = adj[u] & waiting
        while row:
            bit = row & -row
            row ^= bit
            v = bit.bit_length()-1
            adj[u] ^= bit
            adj[v] ^= first
            search(waiting ^ first ^ bit, missed)
            adj[u] ^= bit
            adj[v] ^= first

    if n%2:
        for v in range(n):
            search(full ^ (1 << v), v)
    else:
        search(full, None)
    return leaves


def small():
    exceptions = []
    for n in range(4,19,2):
        hist = Counter()
        leaves = 0
        graphs = Path(f'results/c{n}.g6').read_bytes().splitlines()
        words = Path(f'results/c{n}.min').read_text().splitlines()
        for raw,word in zip(graphs, words, strict=True):
            order,edges = read_graph(raw)
            assert n == order and len(edges) == 3*n//2
            if word == 'UNSAT':
                exceptions.append(identify(n,edges))
            else:
                r = validate(n,edges,word)
                leaves += lower(n,edges,r)
                hist[r] += 1
        print(n,'verified minima',sorted(hist.items()),'perfect matchings tested',leaves,flush=True)
    assert exceptions == ['petersen','tietze']
    print('Exceptions identified:',*exceptions)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    small()
