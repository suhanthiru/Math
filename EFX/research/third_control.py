"""Independent finite checks for research/third_matching.md. Standard Python."""
from collections import Counter
from itertools import permutations, product
from random import Random

GOODS = (1, 2, 4)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def graph(values, floors, masks):
    """Ordinary acceptance with the stated floors, regardless of slot owners."""
    out = []
    for row, floor in zip(values, floors, strict=True):
        limit = max([floor] + [row[j][m ^ d] for j, m in enumerate(masks)
                               for d in GOODS if m & d])
        out.append(tuple(j for j, m in enumerate(masks) if row[j][m] >= limit))
    return out


def match(edges, vacant=None):
    """Cover all rows by augmenting paths. Last entry holds the vacant slot."""
    holder = [None] * (len(edges) + 1)

    def augment(i, seen):
        for j in edges[i]:
            if j == vacant or j in seen:
                continue
            seen.add(j)
            if holder[j] is None or augment(holder[j], seen):
                holder[j] = i
                return True
        return False

    for i in range(len(edges)):
        if not augment(i, set()):
            return None
    order = [None] * len(holder)
    for j, i in enumerate(holder):
        order[-1 if i is None else i] = j
    return order


def utility(v, masks, order):
    return tuple(row[j][masks[j]] for row, j in zip(v, order))


def improve(v, floors, masks, vacant=None):
    """Lexicographic Pareto maximization under lower bounds, free slot optional."""
    edges = graph(v, floors, masks)
    candidate = match(edges, vacant)
    if candidate is None:
        return None
    for i, row in enumerate(v):
        old = edges[i]
        for price in sorted({row[j][masks[j]] for j in old}, reverse=True):
            edges[i] = tuple(j for j in old if row[j][masks[j]] == price)
            candidate = match(edges, vacant)
            if candidate is not None:
                break
        check(candidate is not None, 'infeasible increase')
    return utility(v, masks, candidate), candidate


def check_assignment(v, floors, masks, order):
    check(sorted(order) == list(range(len(masks))), 'lost or repeated token')
    for i, row in enumerate(v):
        own = row[order[i]][masks[order[i]]]
        check(own >= floors[i], 'lost floor')
        for j, m in enumerate(masks):
            for d in GOODS:
                if m & d:
                    check(own >= row[j][m ^ d], 'deletion too large')


def choices(v, floors, masks):
    edges = graph(v, floors, masks)
    actual = {}
    for slot in range(len(masks)):
        order = match(edges, slot)
        if order is not None:
            check(order[-1] == slot, 'wrong vacancy')
            check_assignment(v, floors, masks, order)
            actual[slot] = order
    if len(masks) <= 5:
        direct = {q[-1] for q in permutations(range(len(masks)))
                  if all(q[i] in allowed for i, allowed in enumerate(edges))}
        check(direct == actual.keys(), 'permutation mismatch')
    return actual


def random_table(rng, width, responsive):
    table = [rng.randrange(3 * width)] + [0] * 7
    for mask in (4, 2, 1, 6, 5, 3, 7):
        lower = [table[mask ^ x] for x in GOODS if x & mask]
        if responsive and mask in GOODS:
            lower.extend(table[mask ^ x ^ y] for x in GOODS for y in GOODS
                         if x < y and mask & x and not mask & y)
        table[mask] = max(lower) + rng.randrange(width)
    return tuple(table)


def additive(base, extra):
    return tuple(base + sum(v for d, v in zip(GOODS, extra) if d & m) for m in range(8))


def profile(rng, n, kind):
    rows = []
    for i in range(n):
        width = 2 if kind == 'ties' else 9
        if kind == 'additive':
            extra = [rng.randrange(10) for _ in GOODS]
            if i == n-1:
                extra.sort(reverse=True)
            row = [additive(rng.randrange(25), extra) for _ in range(n)]
        else:
            row = [random_table(rng, width, i == n-1) for _ in range(n)]
            if kind == 'signed':
                row = [tuple(a-10 for a in table) for table in row]
        rows.append(row)
    return rows


def layouts(v, f, stats):
    """Construct one placement or the two exceptional placements. Good 1 ranks first."""
    n = len(v) + 1
    slots = range(n)
    agents = range(len(v))

    def place(*attachments):
        masks = [0] * n
        for j, m in attachments:
            check(masks[j] == 0, 'slot repeated')
            masks[j] = m
        return masks

    def wants(u, a, m):
        return [i for i in agents if v[i][a][m] > u[i]]

    def take(u, order, masks, who):
        order = order.copy()
        order[who], order[-1] = order[-1], order[who]
        check_assignment(v, f, masks, order)
        after = utility(v, masks, order)
        check(after[who] > u[who] and all(x >= y for x,y in zip(after,u)), 'switch not strict')
        final, order = improve(v, after, masks)
        check(masks[order[-1]] == 0, 'no bare vacancy after gain')
        check(not wants(final, order[-1], 0), 'last vacancy envied')
        return order[-1]

    u0, old = improve(v, f, place())
    A = old[-1]
    check(not wants(u0, A, 0), 'bare vacancy envied')
    x = next((d for d in GOODS if wants(u0, A, d)), None)
    if x is None:
        d = next((m for m in (3, 5, 6) if wants(u0, A, m)), None)
        if d is None:
            stats['all on A'] += 1
            return [place((A, 7))]
        B = take(u0, old, place((A, d)), wants(u0, A, d)[0])
        stats['pair first'] += 1
        return [place((A, d), (B, 7 ^ d))]

    masks = place((A, x))
    gain = old.copy()
    i = wants(u0, A, x)[0]
    gain[-1], gain[i] = gain[i], gain[-1]
    check_assignment(v, f, masks, gain)
    u, initial = improve(v, utility(v, masks, gain), masks)
    B = initial[-1]
    check(B != A and not wants(u, B, 0), 'initial bare vacancy')
    t = tuple(max(f[i], row[A][0], row[B][0]) for i, row in enumerate(v))
    check(all(a >= b for a, b in zip(u, t)), 'threshold')
    bare = set(slots) - {A, B}
    H = [tuple(j for j in slots if j in bare and row[j][0] >= t[i])
         for i, row in enumerate(v)]
    # Compact the token indices before passing the k-1 slot problem to match.
    index = {j: a for a, j in enumerate(sorted(bare))}
    P = {i for i in agents if match([tuple(index[j] for j in H[r])
                                    for r in agents if i != r]) is not None}
    N = set().union(*(H[i] for i in P))
    check(len(N) == len(P)-1 and any(v[i][B][0] >= t[i] for i in P), 'P properties')
    D = {d for d in GOODS if any(v[i][A][d] >= t[i] for i in P)}
    check(x in D, 'first bonus not viable')
    options = []
    for held, free in ((A, B), (B, A)):
        for d in GOODS:
            if not (d in D if held == A else D - {d}):
                continue
            item = improve(v, u, place((held, d)), free)
            if item is not None:
                score, order = item
                options.append((score, held, free, d, order))
    score, held, free, d, order = max(options, key=lambda x: x[0])
    stats['held A' if held == A else 'held B'] += 1
    unused = [m for m in GOODS if m != d]
    z = next((m for m in unused if wants(score, free, m)), None)
    if z is None:
        solo = next(m for m in unused if free == B or m in D)
        first = place((held, d), (free, solo))
        check({A, B} <= choices(v, f, first).keys(), 'before doubling')
        check_assignment(v, f, place((held, d), (free, 7 ^ d)), order)
        stats['double on vacant'] += 1
        return [place((held, d), (free, 7 ^ d))]
    if free == B or z in D:
        first = place((held, d), (free, z))
        check({held, free} <= choices(v, f, first).keys(), 'two vacancies')
        C = take(score, order, first, wants(score, free, z)[0])
        stats['third bare slot'] += 1
        return [place((held, d), (free, z), (C, 7 ^ d ^ z))]

    # A+z is wanted but cannot be assigned within P. Use the earlier u matching.
    outside = set(agents) - P
    who = wants(score, A, z)[0]
    check(who in outside and x < z and who in wants(u, A, z), 'exceptional wanter')
    path = [who]
    while True:
        j = initial[path[0]]
        check(j in bare and j not in N, 'outside slot')
        parents = wants(u, j, 0)
        if not parents:
            break
        check(set(parents) <= outside and not set(parents) & set(path), 'bad envy path')
        path.insert(0, parents[0])
    C = initial[path[0]]
    y = 7 ^ x ^ z
    one = place((A, x), (B, y), (C, z))
    two = place((A, z), (B, y), (C, x))
    # Reconstruct all three explicit witnesses, including the shared one.
    edges = graph(v, f, one)
    check(all(C not in H[i] and v[i][C][0] < t[i] for i in P), 'source in P neighborhood')
    common = match([tuple(j for j in edges[i] if j == B or j in N) if i in P
                    else (initial[i],) for i in agents], A)
    check(common is not None and common[-1] == A, 'common matching')
    check_assignment(v, f, one, common)
    check_assignment(v, f, two, common)
    check_assignment(v, f, one, initial)  # leaves B vacant
    shifted = common.copy()
    for i,j in zip(path, path[1:]):
        shifted[i] = initial[j]
    shifted[who] = A
    shifted[-1] = C
    check_assignment(v, f, two, shifted)
    check(all(v[i][shifted[i]][two[shifted[i]]] > u[i] for i in path), 'path shift')
    check({A, B} <= choices(v, f, one).keys(), 'A and B')
    check({A, C} <= choices(v, f, two).keys(), 'A and C')
    stats['two layouts'] += 1
    if C not in choices(v, f, one):
        stats['domination needed at C'] += 1
    if B not in choices(v, f, two):
        stats['second lacks B'] += 1
    if len(path) > 1:
        stats['nontrivial exception path'] += 1
    return [one, two]


def trial(values, f, stats):
    v = values[:-1]
    p = values[-1]
    n = len(values)
    if any(r[1] == r[2] or r[2] == r[4] for r in p):
        stats['exceptional singleton tie'] += 1
    if any(r[3] < r[5] or r[5] < r[6] for r in p):
        stats['exceptional pair reversal'] += 1
    if any(any(T[m] - T[0] != sum(T[d] - T[0] for d in GOODS if m & d)
               for m in (3, 5, 6, 7)) for row in v for T in row):
        stats['ordinary nonadditivity'] += 1
    for row in values:
        check(len(row) == n and all(len(table) == 8 for table in row), 'shape')
        check(all(table[m] >= table[m ^ d] for table in row
                  for m in range(8) for d in GOODS if m & d), 'monotonicity')
    check(all(table[1] >= table[2] >= table[4] for table in p), 'exceptional ranking')
    old = choices(v, f, [0] * n)
    check(old, 'old matching required')
    result = layouts(v, f, stats)
    offers = {}
    witnesses = set()
    for a, masks in enumerate(result):
        check(all(0 <= m <= 7 for m in masks), 'mask range')
        check(all(sum(bool(m & x) for m in masks) == 1 for x in GOODS), 'missing bonus')
        for j, order in choices(v, f, masks).items():
            witnesses.add((j, masks[j]))
            choice = (p[j][masks[j]], a, order)
            offers[j] = max(choice, offers.get(j, choice))
    check(old.keys() <= offers.keys(), 'lost old choice')
    for masks in result:
        for j, m in enumerate(masks):
            if m:
                check((j,m) in witnesses or m in GOODS and
                      any((j,d) in witnesses and d < m for d in GOODS), 'ranking witness')
                check(j in offers and offers[j][0] >= p[j][m], 'uncovered augmentation')
    best, a, order = max(offers.values())
    masks = result[a]
    check_assignment(v, f, masks, order)
    check(best == p[order[-1]][masks[order[-1]]], 'chooser value')
    check(all(best >= p[j][0] for j in old), 'chooser floor')
    check(all(best >= p[j][m] for j, m in enumerate(masks) if m), 'chooser full target')
    stats['profiles'] += 1
    if len(old) == n:
        stats['initially secretive'] += 1


def threshold_control():
    """Failure of the availability implication if the common thresholds are dropped."""
    v = [[additive(x, (0, 1, 0)) for x in row]
         for row in ((3, 1, 1, 1), (1, 2, 1, 2), (1, 1, 2, 2))]
    f = (1, 2, 2)
    old, one, two = (0, 0, 0, 0), (0, 1, 6, 0), (0, 6, 1, 0)
    for masks in (old, one, two):
        check_assignment(v, f, masks, (0, 1, 2, 3))
    available = [sorted(choices(v, f, masks)) for masks in (old, one, two)]
    check(available == [[0, 1, 2, 3], [1, 3], [2, 3]], 'threshold control')
    print('Different thresholds can lose old label 0. Vacancies before and after', available)


def run():
    threshold_control()
    binary = [row for row in product((0,1), repeat=8)
              if all(row[m] >= row[m^d] for m in range(8) for d in GOODS if m&d)]
    counts = Counter()
    neutral = [(0,)*8, (0,)*8]
    for a,b in product(binary, repeat=2):
        for f in (0,1):
            if f <= max(a[0], b[0]):
                trial([[a,b],neutral],[f],counts)
    print('All feasible one-row binary tables and binary floors', sorted(counts.items()))
    rng = Random(271221)
    total = counts.copy()
    for kind in ('additive', 'ties', 'monotone', 'signed'):
        stats = Counter()
        for rep in range(1500):
            n = 1 + rep % 13
            values = profile(rng, n, kind)
            f = [row[i][0] - (rng.randrange(12) if rep % 3 else 0)
                 for i, row in enumerate(values[:-1])]
            try:
                trial(values, f, stats)
            except Exception:
                print('failure', kind, rep, f, values)
                raise
        print(kind, sorted(stats.items()), flush=True)
        total.update(stats)
    check(all(total[k] for k in ('all on A', 'pair first', 'held A', 'held B',
                                  'double on vacant', 'third bare slot', 'two layouts',
                                  'nontrivial exception path', 'ordinary nonadditivity',
                                  'exceptional pair reversal', 'exceptional singleton tie',
                                  'domination needed at C', 'second lacks B')),
          'coverage')
    print('PASS', sorted(total.items()))


if __name__ == '__main__':
    run()
