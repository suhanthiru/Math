"""Monotone SAT restricted to the four-star box at different scales."""
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
import itertools as it,sys,time,json
from pathlib import Path

def runs(k,step=1,extra=True,save=False,cf=60000):
    t=time.monotonic()
    n=2*k
    assert n%step==0
    V=range(4)
    # common, T0-T3, S01,S02,S03
    W=[n,3*k,k,k,k,n,n,n]
    def cover(i,j):
        return [0]+[u+1 for u in V if u!=i and u!=j]+([4+j] if i==0 else [])
    with Solver(name='cadical195') as sat:
        nv=1
        sat.add_clause([1])
        def card(ls,amount,upper=False):
            nonlocal nv
            amount-=ls.count(1)
            ls=[b for b in ls if abs(b)>1]
            if amount<=0 and not upper:return
            if amount<0 or amount>len(ls):sat.add_clause([]);return
            if amount==0 or amount==len(ls):
                if not upper and amount==0:return
                for b in ls:sat.add_clause([b if amount else -b])
                return
            method=CardEnc.equals if upper else CardEnc.atleast
            enc=method(lits=ls,bound=amount,top_id=nv,encoding=EncType.seqcounter)
            nv=enc.nv;sat.append_formula(enc.clauses)
        rows={}
        for x in it.product(range(0,n+1,step),repeat=4):
            row=[];r=sum(x);s=sum(v>0 for v in x)
            for a,m in enumerate(W):
                p,q=0,m
                if a==0:p=max(x)
                elif a<=4:
                    if s<=3:q=k
                    if s<=2 and x[a-1]>0:q=0
                    if s<=1:q=0
                    if x.count(n)>=3:p=k
                    if x.count(n)==2 and x[a-1]<n:p=k
                elif s<=3 or not extra:q=0
                q=min(q,r)
                assert p<=q
                row.append([1]*p+list(range(nv+1,nv+1+q-p))+[-1]*(m-q))
                nv+=q-p
                for l,b in zip(row[-1],row[-1][1:]):
                    if l!=1 and b!=-1:sat.add_clause([-b,l])
            rows[x]=row
            card(sum(row,[]),r,True)
            for i,j in it.combinations(V,2):
                tot=x[i]+x[j]
                if tot<=max(x):continue
                card(sum([row[a] for a in cover(i,j)],[]),tot)
            for i in V:
                if not x[i]:continue
                u=x[:i]+(x[i]-step,)+x[i+1:]
                for a,b in zip(sum(rows[u],[]),sum(row,[])):
                    if a!=-1 and b!=1:sat.add_clause([-a,b])
        print('case',k,step,extra,len(rows),nv,sat.nof_clauses(),'s',time.monotonic()-t,flush=True)
        sat.conf_budget(cf)
        ok=sat.solve_limited()
        print('sat',ok,sat.accum_stats(),'s',time.monotonic()-t,flush=True)
        if ok and save:
            true=set(sat.get_model())
            T=[[x,[sum(a in true for a in block) for block in v]] for x,v in rows.items()]
            Path(f'tmp/scale_{k}_{step}.json').write_text(json.dumps(T))
        return ok
if __name__=='__main__':
    for y in sys.argv[1:]:
        k,s=map(int,y.split('_'))
        runs(k,s,True,True)
