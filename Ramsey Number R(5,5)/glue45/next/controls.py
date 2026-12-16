from collections import Counter
from pathlib import Path
def g6(b):
    n=b[0]-63
    r=[0]*n
    k=0
    for j in range(1,n):
        for i in range(j):
            if ((b[1+k//6]-63) >> (5-k%6))&1:
                r[j]|=1<<i
                r[i]|=1<<j
            k+=1
    return r
stats=Counter()
degree=Counter()
codes=Counter()
for line in Path('../../data/catalogue.g6').read_bytes().splitlines():
    g=g6(line)
    for h in [g,[((1<<42)-1)^(1<<i)^r for i,r in enumerate(g)]]:
        for i,r in enumerate(h):
            degree[r.bit_count()]+=1
            for j in range(i):
                if r>>j&1:
                    c=(r&h[j]).bit_count()
                    codes[c]+=1
                    if c<=3:stats[(c,tuple(sorted((r.bit_count(),h[j].bit_count()))))]+=1
print(degree,codes,stats)
