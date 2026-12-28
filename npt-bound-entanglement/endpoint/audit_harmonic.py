"""Check the two reported five-step cutoffs by enumerating every subdivision."""
from itertools import product
from fractions import Fraction as F
from math import perm,prod
K=F(49,24)
patterns=set()
for tail in product(range(6),repeat=5):
    seq=(0,)+tail
    if any(x==y for x,y in zip(seq,tail)):continue
    labels=list(dict.fromkeys(seq))
    patterns.add(tuple(labels.index(x) for x in seq))
for n,m in [(10,313),(20,198986)]:
    costs=[None]+[K*(F(a,10000)**n+(K**i-1)*F(b,10000)**n) for i,(a,b) in enumerate([(6000,6000),(3233,2914),(1732,1344),(867,771),(443,382)])]
    totals=[F(0),F(0)]
    for seq in patterns:
        options=[]
        for mask in range(16):
            c=[0]+[i+1 for i in range(4) if mask>>i&1]+[5]
            parts=list(zip(c,c[1:]))
            if all(len(set(seq[i:j+1]))==j-i+1 for i,j in parts):
                options.append(prod(costs[j-i] for i,j in parts))
        for t in (0,1):
            totals[t]+=min(options)*perm(m+t-2,len(set(seq))-1)
    assert totals[0]<1<=totals[1]
    print(n,m,len(patterns),*map(float,totals))
