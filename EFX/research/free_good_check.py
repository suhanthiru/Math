"""Independent finite controls for free_good.md. Python standard library."""
from itertools import product, combinations_with_replacement
from collections import Counter
from random import Random

def check(weights, queries, label):
    n=len(weights[0])
    full=(1<<n)-1
    price=[[sum(row[j] for j in range(n) if x>>j&1) for x in range(full+1)] for row in weights]
    loss=[[max([row[x^(1<<j)] for j in range(n) if x>>j&1],default=0)
           for x in range(full+1)] for row in price]
    choices=[]
    for a in range(full+1):
        b=full^a
        choices.append((a,b,False))
        for s in range(n):
            if b>>s&1:choices.append((a,b^(1<<s),True))
    can=[0]*3
    covers=[0]*3
    fails=[0]*3
    tables=[{p:sum((q[v]<=p)<<t for t,q in enumerate(queries)) for p in set(price[v])} for v in range(3)]
    for k in range(3):
        i,j=sorted({0,1,2}-{k})
        for a,b,missing in choices:
            if price[i][a]<loss[i][b] or price[j][b]<loss[j][a]:continue
            rows=tables[i][price[i][a]] & tables[j][price[j][b]]
            if missing:can[k]|=rows
            else:
                covers[k]|=rows
                fails[k]|=rows & ~tables[k][max(loss[k][a],loss[k][b])]
    accepted=(covers[0]|covers[1]|covers[2])&~(fails[0]|fails[1]|fails[2])
    for k in range(3):
        i,j=sorted({0,1,2}-{k})
        local=(covers[i]|covers[j])&~(fails[i]|fails[j])
        if (local|accepted)&~can[k]:raise ValueError((label,weights,k,'missing spare'))
        stats[label,'local checks']+=local.bit_count()
    stats[label,'profiles']+=len(queries)
    stats[label,'global']+=accepted.bit_count()
    if any(min(w)==0 for w in weights):stats[label,'accepted with a zero']+=accepted.bit_count()
    for t,q in enumerate(queries):
        if min(q)==0 and (accepted>>t)&1:stats[label,'accepted with a zero minimum']+=1

stats=Counter()
for n in range(1,5):
    cases=list(product(range(n+1),repeat=3))
    for rows in combinations_with_replacement(product(range(2),repeat=n),3):
        check(rows,cases,'binary')
rng=Random(989807)
for n in range(4,9):
    for _ in range(240):
        rows=[[rng.randrange(6) for x in range(n)] for i in range(3)]
        cases=[tuple(rng.randrange(sum(row)//2+2) for row in rows) for j in range(12)]
        check(rows,cases,'integer')
for label in ['binary','integer']:
    if stats[label,'global']<500:raise ValueError('coverage')
    print('PASS',label,{key:c for (l,key),c in stats.items() if l==label})
