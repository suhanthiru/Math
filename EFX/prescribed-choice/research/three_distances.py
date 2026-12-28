from itertools import permutations, product
from collections import Counter
from functools import cache

def distances(rows):
    m = len(rows[0])-2
    Q, J = (1 << m)-1, 3 << m
    prices, demands = [], []
    for r in rows:
        v = [0]
        for j,x in enumerate(r):
            v.extend([y + (x << (m+2)) + (1 << j) for y in v])
        prices.append(v)
        demands.append([max((v[s ^ (1 << j)] for j in range(m+2)
                             if (s >> j) & 1), default=0) for s in range(len(v))])

    @cache
    def splits(x):
        # Nonempty parts are necessary at every assigned slot.
        r = Q-x
        a = (r-1) & r
        options = []
        while a:
            b = r-a
            if a < b:
                floors = [max(d[x], d[a], d[b], d[J]) for d in demands]
                if any(all(v[slot] >= f for v,slot,f in zip(prices,p,floors))
                       for p in permutations((a,b,J))):
                    options.extend((a,b))
            a = (a-1) & r
        return options

    counts = Counter()
    for labels in product(range(3), repeat=m):
        parts = [0,0,0]
        for j,t in enumerate(labels):
            parts[t] |= 1 << j
        x,y,z = parts
        if not 0 < x < y < z or not all(map(splits,parts)):
            continue
        costs = [min((a ^ u).bit_count() for a in splits(b))
                 for b,u in [(x,y),(y,z),(z,x)]]
        counts[tuple(sorted(costs))] += 1
    return dict(sorted(counts.items()))

print(distances([
    [9000,1160,80,310,320,1,6,2,10000,9004,1],
    [100,50,330,160,170,5120,1,5130,10000,9800,1],
    [6200,2200,1500,1000,1000,4650,20,4200,100,10000,1]]))
print(distances([
    [9000,1160,80,310,320,1,6,2,5000,5000,9004,1],
    [100,50,330,160,170,5750,1,4500,5000,5000,9800,1],
    [6200,2200,1500,1000,1000,4650,20,4200,23,27,10000,1]]))
