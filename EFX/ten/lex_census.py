"""Enumerate all incomplete and complete EFX0 allocations of one generic sample.
A development aid for detecting genuinely incomplete lexicographic maxima.
The exhaustive checks do not use any allocation or certificate searcher.
"""
from itertools import permutations
from pathlib import Path
from collections import Counter
import json,sys

people=tuple(range(4))
orders=list(permutations(people))
FULL=1023

def check(ok,message):
    if not ok:
        raise ValueError(message)

def values_and_deletions(rows):
    val=[];cut=[]
    for row in rows:
        table=[sum(a for g,a in enumerate(row) if b>>g&1) for b in range(1024)]
        check(len(set(table))==1024 and min(table)==0,'expected generic positive rows')
        trim=[max((table[b^(1<<g)] for g in range(10) if b>>g&1),default=0)
              for b in range(1024)]
        val.append(table)
        cut.append(trim)
    return val,cut

def census(rows):
    """Disjoint ordered masks with the unused complement as pool.
    Check every cross-row condition before recording a success.
    """
    (va,vb,vc,vd),(ta,tb,tc,td)=values_and_deletions(rows)
    subsets=[[m for m in range(1024) if m&n==m] for n in range(1024)]
    freq=Counter()
    visits=0;complete_visits=0
    best={};complete={}
    for a in range(1024):
        A=va[a]
        for b in subsets[FULL-a]:
            B=vb[b]
            good=A>=ta[b] and B>=tb[a]
            for c in subsets[FULL-a-b]:
                C=vc[c]
                ok=good and A>=ta[c] and B>=tb[c] and C>=tc[a] and C>=tc[b]
                rest=FULL-a-b-c
                complete_visits+=1
                for d in subsets[rest]:
                    visits+=1
                    if not ok or A<ta[d] or B<tb[d] or C<tc[d]:
                        continue
                    E=vd[d]
                    if E<td[a] or E<td[b] or E<td[c]:
                        continue
                    free=(rest-d).bit_count()
                    freq[free]+=1
                    utility=(A,B,C,E)
                    allocation=a,b,c,d
                    for p in orders:
                        objective=utility[p[0]],utility[p[1]],utility[p[2]],utility[p[3]]
                        if p not in best or objective>best[p][0]:
                            best[p]=objective,allocation
                        if not free and (p not in complete or objective>complete[p][0]):
                            complete[p]=objective,allocation
    check(visits==5**10 and complete_visits==4**10,'word inventory')
    print('checked',visits,'including',complete_visits,'complete allocations')
    print('EFX0 by free count',sorted(freq.items()))
    print('incomplete maxima',sum(1 for p in orders if sum(best[p][1])<FULL),'of 24')
    return best,complete

def analyze(sample):
    data,rank=json.loads(sample.read_text())
    check(sorted(rank)==list(people),'not a priority order')
    order=tuple(sorted(people,key=lambda i:rank[i]))
    code=sample.name.split('.')[0]
    old=[];start=0
    for s in map(int,code[1:5]):
        old.append(((1<<s)-1)<<start);start+=s
    old=tuple(old)
    rows=[[1024*a+(1<<g) for g,a in enumerate(row)] for row in data]
    print(code,'raw',data,'order',order,'old',old)
    best,complete=census(rows)
    for p in orders:
        if best[p]!=complete[p] or p==order:
            print(p,best[p],complete[p])
    print('sample equals maximum',old==best[order][1])

if __name__=='__main__':
    for name in sys.argv[1:]:
        analyze(Path(name))
