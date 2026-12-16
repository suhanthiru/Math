"""Test the *sufficient condition* that anchored residual allocations can be ordinary
EFX and also give B the surplus needed against A. Positive generic weights."""
import itertools,sys,time,json
from pathlib import Path
from z3 import *
A,B,C,D=agents=range(4)
goods=range(6)
patterns=[]
for p in itertools.product(agents,repeat=6):
    if set(p)!=set(agents):continue
    patterns.append((p,[tuple(g for g in goods if p[g]==i) for i in agents]))
def try_gap(mode=0):
    rows=[[Real(f'x{i}_{g}') for g in goods] for i in agents]
    s=SolverFor('QF_LRA')
    for r in rows:
        s.add(*(x>=1 for x in r))
    s.add(*(a>b for a,b in zip(rows[B],rows[B][1:])))
    gap=rows[B][mode]
    n=0; start=time.perf_counter()
    while s.check()==sat:
        m=s.model()
        v=[[m[x].as_fraction() for x in r] for r in rows]
        h=v[B][mode]
        best=[]
        for p,a in patterns:
            for i,vi in enumerate(v):
                own=sum(vi[g] for g in a[i])
                for j in agents:
                    if i==j:continue
                    t=[vi[g] for g in a[j]]
                    if own<sum(t)-min(t)+(h if i==B and j==A else 0):break
                else:continue
                break
            else:best.append((p,a))
            if len(best)>=4:break
        if not best:
            print("gap position",mode+1,"countermodel",n,"steps",round(time.perf_counter()-start,2))
            for r in v:print(' '.join(map(str,r)))
            return False
        for p,a in best:
            clauses=[]
            for i,r in enumerate(rows):
                own=sum(r[g] for g in a[i])
                for j in agents:
                    if j==i:continue
                    for h in a[j]:
                        clauses.append(own<sum(r[g] for g in a[j] if g!=h)+(gap if i==B and j==A else 0))
            s.add(Or(clauses));n+=1
    print("gap position",mode+1,s.check(),n,"steps",round(time.perf_counter()-start,2))
    return True
if __name__=='__main__':
    for mode in range(6):
        if try_gap(mode):break
