"""Find a partition of six residual goods with directed envy constraints.
Syntax AB is the requirement that A not envy B. --relax uses the minimum
item value as a surplus against that target instead of the full bundle.
Each output consists of a witness or an explicit menu for fresh checking.
"""
from offset import *
import argparse

def attempt(t,policy,folder,maxseconds,sort=True):
    arcs={(ord(e[0])-65,ord(e[1])-65) for e in t.split(',')}
    if any(i not in agents or j not in agents or i==j for i,j in arcs):raise ValueError(arcs)
    rows=[[Real(f'x{i}_{g}') for g in goods] for i in agents]
    s=SolverFor('QF_LRA')
    for r in rows:s.add(*(x>=1 for x in r))
    counts=[sum(1 for a,b in arcs if a==i) for i in agents]
    h=counts.index(max(counts))
    if sort:s.add(*(x>=y+1 for x,y in zip(rows[h],rows[h][1:])))
    def score(p):
        owners,a=p
        # Prefer the row with the unknown condition getting its better picks.
        return (sum(len(a[j])-len(a[i]) for i,j in arcs),sum(a[h]))
    deck=sorted(patterns,key=score)
    menu=[];start=time.perf_counter()
    while True:
        status=s.check()
        if status!=sat:break
        if time.perf_counter()-start>maxseconds:
            status=unknown;break
        m=s.model()
        v=[[m[x].as_fraction() for x in r] for r in rows]
        D=[int(1) for _ in agents]
        from math import lcm
        for i,r in enumerate(v):
            D[i]=lcm(*(x.denominator for x in r))
            v[i]=[int(x*D[i]) for x in r]
        lows=list(map(min,v))
        best=[]
        for p,a in deck:
            for i,vi in enumerate(v):
                own=sum(vi[g] for g in a[i])
                for j in agents:
                    if i==j:continue
                    q=[vi[g] for g in a[j]]
                    extra=0
                    if (i,j) in arcs:
                        extra=min(q) if policy=='full' else lows[i] if policy=='min' else min(q+[sorted(vi)[int(policy)]])
                    if own<sum(q)-min(q)+extra:break
                else:continue
                break
            else:best.append((p,a))
            if len(best)>=4:break
        if not best:break
        for p,a in best:
            clauses=[]
            for i,r in enumerate(rows):
                own=sum(r[g] for g in a[i])
                for j in agents:
                    if j==i:continue
                    if (i,j) not in arcs:
                        for u in a[j]:clauses.append(own<sum(r[g] for g in a[j] if g!=u))
                    elif policy=='full':clauses.append(own<sum(r[g] for g in a[j]))
                    elif policy=='min':
                        for u in a[j]:
                            gap=own-sum(r[g] for g in a[j] if g!=u)
                            clauses.append(And(*(gap<x for x in r)))
                    else:raise ValueError(policy)
            s.add(Or(clauses));menu.append(''.join(map(str,p)))
    print(t,policy,status,len(menu),round(time.perf_counter()-start,2),v if status==sat else '',flush=True)
    if status!=unknown:
        folder.mkdir(exist_ok=True,parents=True)
        d=dict(arcs=sorted(arcs),policy=policy,pivot=h if sort else None)
        if status==sat:d['witness']=v
        else:d['menu']=menu
        (folder/(policy+'_'+t+'.json')).write_text(json.dumps(d))
    return status
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('codes',nargs='+')
    p.add_argument('--out',type=Path,default=Path('priv'))
    p.add_argument('--seconds',type=int,default=45)
    p.add_argument('--policy',choices=['full','min'],default='full')
    args=p.parse_args()
    for t in args.codes:attempt(t,args.policy,args.out,args.seconds)
