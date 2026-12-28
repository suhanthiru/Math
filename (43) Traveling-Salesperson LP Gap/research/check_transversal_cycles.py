"""Exact integer cycle decompositions in transversal-cycles.md."""
from collections import Counter, defaultdict
from itertools import product
from random import Random


def euler(start, out, dest):
    stack, edges, order = [start], [], []
    while stack:
        x = stack[-1]
        if out[x]:
            i = out[x].pop()
            edges.append(i)
            stack.append(dest[i])
        else:
            stack.pop()
            if edges:
                order.append(edges.pop())
    return order[::-1]


def circuits(n):
    if n == 3:
        # Uniform law, two opposite triangles and one traversal of both.
        return [[0, 1, 2], [0, 2, 1], [0, 1, 2, 0, 2, 1]]
    ans = []
    for k in range(3):
        # Euler tour with two parallel copies of the matching connector,
        # traversing the long path through its contact on both triangles.
        u, v = (k+1) % 3, (k+2) % 3
        walk = [u, k, v, v+3, k+3, u+3]
        walk[2:2] = [k+3, k]
        ans.extend([walk, walk[::-1]])
    return ans


def intervals(a, b, D):
    # Cyclic (a,b] in one rim, returned as half-open ordinary intervals.
    assert a != b and a//D == b//D
    if a < b:
        return [(a+1, b+1)]
    top = (a//D+1)*D
    return [(u, v) for u, v in ((a+1, top), (top-D, b+1)) if u < v]


def run(n, seed):
    rng = Random(seed)
    walks = circuits(n)
    h, q = (4, 12) if n == 3 else (8, 30)
    block, D = q*h, q*q*h
    size = n*D
    types = Counter((a, b) for w in walks for a, b in zip(w, w[1:]+w[:1]))
    assert all(types[a, b] == types[b, a] for a, b in types)
    assert len(walks)*q*q == 3*D//4
    if n == 3:
        assert len(types) == 6 and set(types.values()) == {2}
    else:
        assert len(types) == 18 and all(c == (4 if abs(a-b) == 3 else 2)
                                        for (a, b), c in types.items())
    color = [0, 1, 2, 1, 2, 0][:n]
    assert all(color[a] != color[b] for a, b in types)
    # Each of the three distinct shifts below forms a uniform pair with either other.
    out, dest, pool = [], [], defaultdict(list)
    for i in range(n*q):
        targets = [w*q+j for (v, w), c in types.items() if v == i//q
                   for j in range(q) for _ in range(c)]
        assert len(targets) == block
        rng.shuffle(targets)
        out.append(list(range(i*block, (i+1)*block)))
        rng.shuffle(out[-1])
        for j in targets:
            pool[i, j].append(len(dest))
            dest.append(j)
    order = euler(0, out, dest)
    assert len(order) == size and sorted(order) == list(range(size))
    Z, Zinv = [-1]*size, [-1]*size
    for i, j in zip(order, order[1:]+order[:1]):
        Z[i] = j
        Zinv[j] = i
        assert dest[i] == j//block
    R = [i+1 if (i+1) % D else i+1-D for i in range(size)]
    L = [R[j] for j in Z]
    assert sorted(L) == list(range(size)) and all(i//D != L[i]//D for i in range(size))
    chosen = [0]*size
    diff = [0]*(size+1)
    count = direct = 0
    patterns = set()
    for w in walks:
        # Fix the ordering of visits and interval lengths before rotations.
        idx = [[j for j, a in enumerate(w) if a == v] for v in range(n)]
        arrival, departure = [0]*len(w), [0]*len(w)
        for v, seq in enumerate(idx):
            rng.shuffle(seq)
            a = 0
            for t, i in enumerate(seq):
                arrival[i] = a
                a += 1 if t else q//3-(len(seq)-1)
                departure[i] = a
                a += 1 if t else 2*q//3-(len(seq)-1)
            assert a == q
        for x, y in product(range(q), repeat=2):
            offset = [x, y, (x+y) % q]

            def shift(i, values):
                a = w[i]
                return a*q+(values[i]+offset[color[a]]) % q

            sources = [pool[shift(i, departure), shift((i+1) % len(w), arrival)].pop()
                       for i in range(len(w))]
            for i in sources:
                chosen[i] += 1
            ranges = []
            hits = [0]*n
            for j, i in enumerate(sources):
                prev = sources[j-1]
                assert i//D == Z[prev]//D == w[j]
                for a, b in intervals(Z[prev], i, D):
                    diff[a] += 1
                    diff[b] -= 1
                    hits[w[j]] += (b+block-1)//block - (a+block-1)//block
                    ranges.append((a, b))
            ranges.sort()
            assert hits == [q//3]*n
            assert all(a[1] <= b[0] for a, b in zip(ranges, ranges[1:]))
            count += 1
            direct += 1
            active = {i for a, b in ranges for i in range(a, b)}
            other = set(sources)
            assert other <= active
            start = sources[0]
            current = start
            seen = set()
            while current not in seen:
                seen.add(current)
                current = L[current] if current in other else R[current]
            assert current == start and seen == active
            assert {i//D for i in active} == set(range(n))
            for i in range(size) if direct == 1 else ():
                heavy = 1 + int(i in active and i not in other)
                patterns.add((1+int(i in active), heavy, int(i in other)))
                patterns.add((1+int(R[i] in active), heavy, int(Zinv[i] in other)))
    assert patterns == {(1, 1, 0), (2, 2, 0), (2, 1, 1)}
    assert direct == count == 3*D//4
    assert not any(pool.values()) and chosen == [1]*size
    a = 0
    for i in range(size):
        a += diff[i]
        assert a == D//4 and a-chosen[i] == D//4-1
    assert a + diff[-1] == 0
    print("Rims", n, "size", D, "positions", size, "transversals", count,
          "explicit orbit checks", direct, "local patterns", sorted(patterns))


if __name__ == "__main__":
    for n in (3, 6):
        run(n, n+72)
