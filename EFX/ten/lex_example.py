"""Exact counterexample to requiring every step to increase the priority vector.

All 5^10 assignments are checked without using the construction, any move list
or the finite refutations. --moves also checks the constructor on both maxima.
The weight matrix encodes the positive integers 1024*w[i][g] + 2^g.
"""
from itertools import permutations
from pathlib import Path
from collections import Counter
import argparse, sys

W = [
    [14,5,4,1,1,1,1,6,1,12],
    [1,19,19,19,34,2,9,24,32,24],
    [23,6,9,4,20,2,4,8,1,1],
    [1,1,1,1,2,2,7,5,3,1],
]
V = [[1024*u+(1<<g) for g,u in enumerate(row)] for row in W]

# Both orders put agent 3 first and agent 1 last. Mask columns are always
# in the original agent order 0,1,2,3. The second item of each pair is
# the greatest complete allocation in the indicated order.
EXPECTED = {
    (3,0,2,1):((1,14,48,448),(1,46,528,448)),
    (3,2,0,1):((544,14,1,448),(528,46,1,448)),
}

people=tuple(range(4))
orders=list(permutations(people))
FULL=1023

def check(ok,message):
    if not ok:
        raise ValueError(message)

def values_and_deletions(rows,generic=True):
    val=[];cut=[]
    for row in rows:
        table=[sum(a for g,a in enumerate(row) if b>>g&1) for b in range(1024)]
        check((not generic or len(set(table))==1024) and min(table)==0,'expected generic positive rows')
        trim=[max((table[b^(1<<g)] for g in range(10) if b>>g&1),default=0)
              for b in range(1024)]
        val.append(table)
        cut.append(trim)
    return val,cut

def census(rows,counts=None,generic=True):
    """Disjoint ordered masks with the unused complement as pool.
    Check every cross-row condition before recording a success.
    """
    (va,vb,vc,vd),(ta,tb,tc,td)=values_and_deletions(rows,generic)
    subsets=[[m for m in range(1024) if m&n==m] for n in range(1024)]
    freq=Counter()
    visits=0;complete_visits=0
    best={};complete={}
    top=[-1,-1];mult=[0,0]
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
                    which=int(free==0)
                    if E>top[which]:
                        top[which]=E
                        mult[which]=0
                    if E==top[which]:
                        mult[which]+=1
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
    if counts is None:
        check([freq[k] for k in range(11)]==
              [1578,4838,6807,5781,3467,2056,5040,2880,540,40,1],'EFX counts')
    else:
        check((freq.total()-freq[0],freq[0],*top)==counts,'primary counts')
        check(mult[0]==1,'nonunique partial maximum')
    print('EFX0 by free count',sorted(freq.items()))
    print('incomplete maxima',sum(1 for p in orders if sum(best[p][1])<FULL),'of 24')
    return best,complete

def check_cycle(priority,x):
    """Check both incoming claims, including minimality over all four rows."""
    v,trim=values_and_deletions(V)
    p,s,b,a=priority
    z=x[s]
    free=FULL-sum(x)
    check(z==1 and free in (16,512),'singleton or pool')
    own=[v[i][x[i]] for i in people]
    check(all(own[i]>=trim[i][x[j]] for i in people for j in people),'old deletion')
    check(all(own[i]>v[i][free] for i in people),'a free singleton suffices')
    check(v[b][z]>own[b],'missing incoming envy')
    chosen=[]
    for claimant,target in ((s,a),(a,b)):
        check(all(i==target or own[i]>v[i][x[target]] for i in people),'envied source')
        best=max((1<<g for g in range(10) if (x[target]>>g)&1),
                 key=v[claimant].__getitem__)
        parcel=best+free
        check(v[claimant][parcel]>own[claimant],'missing claim')
        check(all(own[i]>=trim[i][parcel] for i in people),'unsafe claim')
        chosen.append(parcel)
    check([x[i].bit_count() for i in (s,a,b,p)]==[1,3,2,3],'wrong cycle')
    print('T1323s011x, middle agent',a,'free mask',free,'parcels',chosen)

def check_constructor(priority,x,goal,path):
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from allocate import Instance, parse
    # These rows have no ties between subsets. A second lift by the
    # allocator preserves every strict comparison between their bundles.
    obj=Instance(parse([V[i] for i in priority]),path)
    record=[]
    obj.solve(record,[x[i] for i in priority])
    check(len(record)==2 and record[-1][0]=='T1323s011x','unexpected proof step')
    result=record[-1][1]
    check(sum(result)==FULL,'expected a complete assignment')
    # A successful move is allowed to choose any complete EFX0 allocation.
    # Check against the enumerated optimum, even when the chosen answer differs.
    values,trim=values_and_deletions(V)
    answer=tuple(result[priority.index(i)] for i in people)
    def utility(t):return tuple(values[i][t[i]] for i in priority)
    check(utility(answer)<=utility(goal)<utility(x),'incorrect comparison with maximum')
    check(all(values[i][answer[i]]>=trim[i][q] for i in people for q in answer),
          'failed a deletion after lifting')
    print('One certified move reached',answer,'with priorities',utility(answer))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--moves',type=Path,help='After enumeration also test the allocator.')
    args=parser.parse_args()
    best,complete=census(V)
    check(set(p for p in orders if best[p]!=complete[p])==set(EXPECTED),'incomplete orders')
    for p,(x,y) in EXPECTED.items():
        check(x==best[p][1] and y==complete[p][1],'incorrect optima')
        check(best[p][0]>complete[p][0] and best[p][0][:2]==complete[p][0][:2],
              'no strict loss')
        print('priority',p,'maximum',best[p],'best complete',complete[p])
        check_cycle(p,x)
        if args.moves:check_constructor(p,x,y,args.moves)
    print('PASS. Two incomplete maxima with the same middle agent.')

if __name__=='__main__':
    main()
