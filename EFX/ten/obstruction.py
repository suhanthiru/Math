"""A singleton three-cycle forced for all six priorities with p first.

The common seven-good core is proved by cases in the note. This script
exhausts its 4^7 partial assignments and checks the explicit allocations
for k special goods. Use --deep to enumerate 5^10 assignments at k=3,
before and after separating ties. --moves checks six proof lookups too.
"""
from itertools import permutations, product
from pathlib import Path
import argparse, sys
from collections import Counter

CORE=((11,6,1,1,1,1,7),(1,6,6,4,4,1,5),(14,1,8,9,2,2,1))
FLOOR=(11,12,13)
N=range(4)

def need(h,reason):
    if not h:
        raise ValueError(reason)

def checked_core():
    # Ordered lists of the goods z,r,q,d,e,t,f. The last label denotes free.
    candidates=[]
    kept=[]
    for word in product(range(4),repeat=7):
        y=[{g for g,i in enumerate(word) if i==j} for j in range(3)]
        def v(i,b):return sum(CORE[i][g] for g in b)
        if any(v(i,y[i])<FLOOR[i] for i in range(3)):continue
        candidates.append(word)
        if all(v(i,y[i])>=v(i,b-{g}) for i in range(3) for b in y for g in b):
            kept.append(word)
    need(len(candidates)==15 and kept==[(0,1,1,2,2,2,3)],'core uniqueness')
    print('Seven goods, all',4**7,'partial assignments.',len(candidates),
          'meet the floors. The unique EFX0 survivor is',kept[0])

def instance(k,m=10):
    """Scale the first three rows by 2(k-1) to get positive integers."""
    need(k>=2 and m>=8,'parameters')
    high=list(range(6,6+k))
    f=6+k
    v=[[2*(k-1)*a for a in row[:6]]+[2*x-1]*k+[2*(k-1)*row[-1]]
       for x,row in zip(FLOOR,CORE)]
    v.append([1]*6+[m+7]+[m]*(k-1)+[1])
    x=[[0],[1,2],[3,4,5],high]
    y=[[0,f],[1,4,5],[2,3],[]]
    for j,g in enumerate(high):y[(3,1,2,0)[j%4]].append(g)
    return v,x,y

def check_efx(v,x,free):
    m=len(v[0])
    need(sorted(sum(x,[])+free)==list(range(m)),'partition')
    for i in N:
        def score(b):return sum(v[i][g] for g in b)
        own=score(x[i])
        for bundle in x:
            gross=score(bundle)
            for g in bundle:
                need(own>gross-v[i][g],('non-strict EFX0 test',m,i,g))

def cycle(v,x,scale=1):
    f=len(v[0])-1
    def val(i,b):return sum(v[i][g] for g in b)
    u=[val(i,b) for i,b in enumerate(x)]
    need(all(v[i][f]<u[i] for i in N),'pool ceiling')
    need(v[2][0]>u[2],'old edge')
    for j in (1,2):
        need(all(u[i]>val(i,x[j]) for i in N if i!=j),'not a source')
    need(val(0,[1,f])>u[0],'first claim')
    need(val(1,[3,4,f])>u[1],'second claim')
    need(all(val(i,[g,f])<u[i] for g in x[2] for i in N),'smaller second claim')
    need(all(val(i,x[3])-v[i][6]<u[i] for i in N),'special deletions')
    # In the first three rows an integer score one below the old floor
    # is strictly insufficient even at the deletion threshold.
    for i in range(3):
        low=(FLOOR[i]-1)*2*(len(x[3])-1)*scale+(scale-1)
        need(low<val(i,x[3])-v[i][6],'floor rounding')
    need(u[3]>sum(v[3])-min(v[3][g] for g in x[3]),'all special goods are necessary')

def separated(v):
    return [[(1<<len(row))*x+(1<<j) for j,x in enumerate(row)] for row in v]

def deep(path):
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from lex_example import census
    raw,x,y=instance(3)
    for rows,counts in ((raw,(42087,1592,37,28)),(separated(raw),(34220,1451,38336,29504))):
        unique=(1,6,56,448)
        partial,full,hi,lo=counts
        best,complete=census(rows,counts=(partial,full,hi,lo),generic=rows!=raw)
        orders=[(3,)+tail for tail in permutations(range(3))]
        for p in orders:
            need(best[p][1]==unique and best[p][0][0]==hi and complete[p][0][0]==lo,
                 ('priorities',p))
        print('Six orders with p first. Best p utility',hi,'complete maximum',lo)
    if path:
        from allocate import Instance, parse
        steps=Counter()
        for p in orders:
            ins=Instance(parse([raw[i] for i in p]),path)
            log=[]
            ins.solve(log,[unique[i] for i in p])
            need(len(log)==2 and log[1][0]=='T1233s012x','expected singleton cycle')
            need(sum(log[1][1])==1023,'incomplete')
            steps[log[1][0]]+=1
        print('All six priorities used a complete certified move.',dict(steps))

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--deep',action='store_true')
    a.add_argument('--moves',type=Path)
    opts=a.parse_args()
    checked_core()
    for k in [*range(2,81),127,128,129,130,257]:
        for h in (8,10,1001):
            v,x,y=instance(k,h)
            for rows in (v,separated(v)):
                check_efx(rows,x,[6+k])
                check_efx(rows,y,[])
                cycle(rows,x,1 if rows is v else (1<<len(rows[0])))
    print('Explicit allocations passed for 84 sizes, three price choices, with and without separation.')
    if opts.deep or opts.moves:deep(opts.moves)
    print('PASS. The singleton cycle can be forced with the outside agent first.')

if __name__=='__main__':
    main()
