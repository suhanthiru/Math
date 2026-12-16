"""Seven-good obstruction. No optimization or satisfiability solver.

T_i and U_i are disjoint triples required to beat row i's threshold.
Every T_j (j != i) and every triple disjoint from it must be at most
that threshold. Find either a single triple marked both ways or two
low triples covering exactly the same six goods as T_i and U_i.
"""
from itertools import combinations, product
from collections import Counter

G = frozenset(range(7))
triples = tuple(map(frozenset,combinations(G,3)))
low = {t:frozenset(r for r in triples if r==t or not t&r) for t in triples}

def check():
    states=[(t,u) for t in triples for u in triples if not t&u]
    # Relabel the first two disjoint triples and the seventh good.
    start = (frozenset((0,1,2)),frozenset((3,4,5)))
    count=Counter()
    for b,c in product(states,repeat=2):
        x = [start,b,c]
        marks = [low[x[(i+1)%3][0]] | low[x[(i+2)%3][0]] for i in range(3)]
        if any(t in marks[i] or u in marks[i] for i,(t,u) in enumerate(x)):
            count['same triple'] += 1
            continue
        for i,(t,u) in enumerate(x):
            if any(q <= (t|u) and (t|u)-q in marks[i] for q in marks[i]):
                count['same six goods'] += 1
                break
        else:
            raise ValueError(('no contradiction',x))
    if len(states)!=140 or sum(count.values())!=19600:raise ValueError('incomplete')
    print('PASS. All 19600 choices after fixing the first row.',dict(count))

if __name__=='__main__':
    check()
