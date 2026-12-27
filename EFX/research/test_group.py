"""Direct physical tests for the group lift."""
from lift_group import lift, check
from random import Random
from fractions import Fraction
from collections import Counter

def verify(v,b,group):
    result=lift(v,b,True)
    if group is not None:
        check(result["group"]==group, "selected group")
    c=result["group"]
    if not c:
        return 0
    a=result["allocation"]
    check(sorted(g for x in a for g in x)==list(range(len(v[0]))),"cover")
    check(all(tuple(a[i])==tuple(b[i]) for i in range(len(b)) if i not in c),"stationary")
    items={g for x in b for g in x}
    check(Counter(tuple(g for g in x if g in items) for x in a)==Counter(map(tuple,b)),
          "token permutation")
    for i,row in enumerate(v):
        u=sum(row[g] for g in a[i])
        check(u>=sum(row[g] for g in b[i]),"utility")
        for x in a:
            for d in x:
                check(u>=sum(row[g] for g in x if g!=d),"physical deletion")
    return len(c)

if __name__=='__main__':
    v=[[21,23,18,9,5,4,3,2,1],
       [17,19,22,7,1,4,2,5,3],
       [20,17,20,8,4,2,5,3,1],
       [2,1,3,80,0,12,2,0,10]]
    old=[[i] for i in range(4)]
    verify(v,old,(0,1,2))
    print('example',lift(v,old,True))
    verify([[1,1,1,1,1,1]]*4,old,None)
    check(lift([[1,1,1,1,1,1]]*4,old)['group'] is None,"strongly connected")
    verify([[0]*7]*3,[[],[],[]],(0,))
    verify([[Fraction(3,2),1,1,1,1],[2,1,1,1,1]],[[0],[1]],(0,1))
    rng=Random(2789)
    sizes=Counter()
    for k in range(8):
        for r in range(32):
            n=1+r%3
            m=n+k
            vals=[[rng.randrange(5,15) for _ in range(n)]+[rng.randrange(6) for _ in range(k)] for _ in range(n)]
            size=verify(vals,[[i] for i in range(n)],None)
            check(size!=0,"active group missing")
            sizes[size]+=1
    for _ in range(40):
        vals=[[rng.randrange(20,25) for _ in range(4)]+[rng.randrange(1,11) for _ in range(6)] for _ in range(3)]
        vals.append([2,2,2,100,1,1,1,1,1,1])
        sizes[verify(vals,old,(0,1,2))]+=1
    print('PASS',sum(sizes.values()),'seeded profiles by group size',dict(sizes))
