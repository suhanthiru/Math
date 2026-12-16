"""Exercise the hand exchanges and common-bottom-block algorithm independently."""
from pathlib import Path
from itertools import permutations, product
from random import Random
from collections import Counter
from fractions import Fraction
import sys, argparse
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from allocate import Instance, signal, need, N, subsets
from exercise import profile, check_step
from extend_bottom import extend

def earlier_cases():
    # Source tags are positive. All remaining entries have an ordinary
    # incoming edge. Insert zero, one or two singleton holders on the arcs.
    for sa in (2, 3):
        sb = 7 - sa
        for ra, rb in product(range(1,sa), range(1,sb)):
            for t in range(3):
                for z in range(3-t):
                    c = [(sa,ra)] + [(1,0)]*t + [(sb,rb)] + [(1,0)]*z
                    yield (c, [1]*(2-t-z))

def double_free():
    yield ([(2,1)]*4, [])
    for s in [2,3]:
        for r in range(1,s):
            group = [(2,1),(2,1),(s,r)]
            yield (group,[4-s])
            for h in range(3):
                yield (group[:h]+[(4-s,0)]+group[h:],[])

def local(folder):
    for mask in range(1024):
        witness = list(subsets(mask))
        direct = [s for s in range(1023, 0, -1) if (s | mask)==mask]
        need(witness==direct,'incomplete submask enumeration')
    print('All 1024 submask lists checked directly',flush=True)
    count = Counter()
    for k, patterns in [(1,earlier_cases()), (2,double_free())]:
        for pattern in patterns:
            c, _ = pattern
            for priority in permutations(N):
                sample = profile(pattern, priority, k)
                if sample is None:
                    continue
                rows,x = sample
                possible = [('two free',rows)] if k==2 else []
                if k==1:
                    sources = {priority.index(i) for i,(s,r) in enumerate(c) if r}
                    bidders = {priority.index((i-1)%len(c)):priority.index(i)
                               for i,(s,r) in enumerate(c) if r}
                    last = max(sources | set(bidders))
                    if last in sources:
                        possible.append(('source direct' if last in bidders else 'source intermediate',rows))
                    else:
                        possible.append(('singleton full',rows))
                        other, = sources - {bidders[last]}
                        r = c[priority[other]][1]
                        alt = [r.copy() for r in rows]
                        for h in signal(x[other])[:r]:
                            alt[last][h] = Fraction(1050,r)
                        possible.append(('singleton path',alt))
                for name,values in possible:
                    instance=Instance(values,folder)
                    y,how=instance.step(x)
                    check_step(instance,x,y)
                    if how=='cycle' and k==1:
                        count['direct pair substitution']+=1
                    else:
                        need(how==('cycle' if k==2 else 'two nonsingletons'),(name,how,priority,pattern))
                        if k==2:
                            count[name]+=1
                        else:
                            i,j=max(sources),min(sources)
                            owner=priority[i]
                            r=c[owner][1]
                            parcel=sum(1<<h for h in signal(x[i])[:r])+(1<<9)
                            direct=instance.v[i][x[j]]>instance.v[i][parcel]
                            before,after=instance.value(x),instance.value(y)
                            need(after[j]>before[j] and all(after[t]>=before[t] for t in N if t!=i),
                                 'loss outside the later source')
                            count['source direct' if direct else 'source intermediate']+=1
    print('Hand exchanges',sum(count.values()),dict(count),flush=True)
    for name in ['two free','source direct','source intermediate']:
        need(count[name]>0, name+' not exercised')

def bottom(rounds):
    rng=Random(917)
    stats=Counter()
    longest=0
    for t in range(rounds):
        m=rng.randrange(0,5)
        # Singletons can realize arbitrary old envy cycles. With more old
        # goods, keep each deletion small by bounding the within-row spread.
        k=1+t%4
        blocks=[list(range(4*m,4*m+k))]
        if t%9==0:
            blocks.extend([list(range(4*m+k+r,4*m+k+r+4)) for r in (0,4)])
        old=[list(range(i*m,i*m+m)) for i in N]
        rows=[]
        for i in N:
            bias = 0 if (t+i)%11==0 else 500
            row = [bias+rng.randrange(1+min(100,bias)) for _ in range(4*m)]
            if m==1 and t%3==0:
                row[(i+1)%4]+=300
            limit = bias
            for b in blocks:
                row.extend(rng.randrange(limit+1) for _ in b)
                limit=min(row[g] for g in b)
            rows.append([Fraction(x,rng.randrange(1,13) if not m else 7+i) for x in row]
                        if m or len(blocks)==1 else row)
        trace=[]
        y=extend(rows,old,blocks,trace)
        for i,row in enumerate(rows):
            got=sum(row[g] for g in y[i])
            need(got>=sum(row[g] for g in old[i]), 'floor')
            for target in y:
                for g in target:
                    need(got>=sum(row[h] for h in target if h!=g),'physical deletion')
        for b in old:
            need(any(set(b)<=set(z) for z in y),'split old bundle')
        stats.update(s['rotations'] for s in trace)
        longest=max(longest,max(s['index']+1 for s in trace))
    invalid = [
        ([[1]*4+[2]]*4, [[0],[1],[2],[3]], None),
        ([[0]*6]*4, [[],[],[],[]], None),
        ([[0]*4]*4, [[0],[1],[2],[2]], None),
        ([[1]*4]*4, [[0,1],[2],[3],[]], []),
        ([[1]*4]*4, [[0],[1],[2],[3]], [[0]]),
    ]
    for case in invalid:
        try:extend(*case)
        except ValueError:continue
        raise AssertionError('bad input accepted')
    print('Bottom tests',rounds,'by rotations',dict(stats),'max words tried',longest,
          'rejections',len(invalid),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--directory',type=Path,default=HERE/'certified')
    p.add_argument('--bottom',type=int,default=120)
    a=p.parse_args()
    local(a.directory)
    bottom(a.bottom)
