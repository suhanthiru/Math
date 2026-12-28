"""Check the singleton example using all allocations and all three-slot matchings."""
from collections import Counter
from itertools import permutations, product

# Each entry is ten times the price in the note. Last two goods form J.
H,K,N = range(3)
BASE = (
    (9000,1160, 80,310,320,   1,6,   2,10000,9004,1),
    ( 100,  50,330,160,170,5120,1,5130,10000,9800,1),
    (6200,2200,1500,1000,1000,4650,20,4200,100,10000,1),
)
LABELS = "udxyzvlgTpq"
M = (1 << 11)-1
Q = (1 << 9)-1
R = (1 << 8)-1
T = 1 << 8
J = M-Q
PERMS = tuple(permutations(range(3)))

def mask(names):
    return sum(1 << LABELS.index(g) for g in names)

def check(condition, label):
    if not condition:
        raise ValueError(label)

def table(entries):
    values = [0]
    deletions = [0]
    for price in entries:
        values.extend([v + price for v in values])
    for s in range(1,M+1):
        deletions.append(max(values[s ^ (1<<j)] for j in range(11) if s & (1<<j)))
    return values,deletions

def allocations(number):
    for bins in product(range(number),repeat=9):
        g = [0]*number
        for j,b in enumerate(bins):
            g[b] |= 1 << j
        yield tuple(g)

def verify(refine):
    rows = [[(2048*v+(1<<j) if refine else v) for j,v in enumerate(r)] for r in BASE]
    w,d = zip(*(table(row) for row in rows))
    check(not refine or all(len(set(v)) == M+1 for v in w), "ties in the refinement")
    thresholds = tuple(de[J] for de in d)
    check(all(w[i][T]>thresholds[i] and w[i][R]<2*thresholds[i] for i in (H,K)), "endpoint prices")
    check(all(w[N][s]<thresholds[N] for s in [1<<j for j in range(9)]),"high bystander item")

    def accepts(i,own,slots):
        return w[i][own] >= max(d[i][s] for s in slots)
    def valid(a):
        slots = a+(J,)
        return all(accepts(i,a[i],slots) for i in range(3))

    original = tuple(mask(names) for names in ("ul","T","vdxyz"))
    check(sum(original)+mask("g")==Q and valid(original), "original witness")
    witness = []
    for a in allocations(4):
        if valid(a[:3]):
            witness.append(a)
    full = [a for a in witness if a[-1]==0]
    steps = [a for a in witness if all(w[i][a[i]] >= w[i][T] for i in (H,K))
             and any(w[i][a[i]] > w[i][T] for i in (H,K))]
    best = [a for a in witness if not any(
        b!=a and all(w[i][b[i]]>=w[i][a[i]] for i in range(3))
        and any(w[i][b[i]]>w[i][a[i]] for i in range(3)) for b in witness)]
    check(not full, "complete witness")
    check(witness == [original+(mask("g"),)], "unexpected other witness")
    check(not steps, "step")
    check(original+(mask("g"),) in best, "original witness dominated")

    # Test all ordered partitions, including empty parts. Choose matching
    # anew after each omission. The last test even permits rotating J.
    counts,high,variable = Counter(),Counter(),Counter()
    for a in allocations(3):
        slots = a+(J,)
        free = expensive = free_j = 0
        for omit in range(3):
            left = tuple(x for j,x in enumerate(a) if j!=omit)
            if any(accepts(H,x,slots) and accepts(K,y,slots)
                   for x,y in (left,left[::-1])):
                free += 1
            if any(accepts(H,x,slots) and accepts(K,y,slots)
                   and w[H][x]>=w[H][T] and w[K][y]>=w[K][T]
                   for x,y in (left,left[::-1])):
                expensive += 1
            others = left+(J,)
            if any(all(accepts(i,others[p[i]],slots) for i in range(3)) for p in PERMS):
                free_j += 1
        counts[free] += 1
        high[expensive] += 1
        variable[free_j] += 1
    check(sum(counts.values())==3**9 and counts[3]==0 and high[3]==0, "three-slot endpoint choice")
    def summary(c):
        return tuple(c[i] for i in range(4))
    print("generic" if refine else "base")
    print("assignments",4**9,"witnesses",len(witness),"Pareto maxima",len(best),"full",len(full),"steps",len(steps))
    print("ordered partitions",3**9,"by number of valid omissions = 0,1,2,3")
    print("both endpoints meet J",summary(counts))
    print("both endpoints meet T",summary(high))
    print("allow any recipient of J",summary(variable))
    check(variable[3] == 0, "variable recipient of J")

if __name__=="__main__":
    verify(False)
    verify(True)
