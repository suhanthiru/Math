import sys,time,itertools,os
sys.path.insert(0,'../.solver')
from pysat.solvers import Solver
squares={i*i%17 for i in range(1,17)}
def choices(n,c,k):
    return [s for s in itertools.combinations(range(n),k) if all(((a-b)%17 in squares)==c for a,b in itertools.combinations(s,2))]
def run(a,b,solver,cap):
    clauses=[]
    for c in (0,1):
        for j in (2,3):
            for L in choices(a,c,j):
                for R in choices(b,c,5-j):
                    clauses.append([(1-2*c)*(i*b+k+1) for i in L for k in R])
    st=time.time()
    with Solver(name=solver,bootstrap_with=clauses) as S:
        S.conf_budget(cap)
        ok=S.solve_limited()
        print(a,b,solver,len(clauses),ok,S.accum_stats(),round(time.time()-st,3),flush=True)
        if ok:
            x=S.get_model()
            print(''.join('1' if i>0 else '0' for i in x),flush=True)
for a,b in [(17,17),(17,16),(16,16)]:
    run(a,b,'cadical195',50000)
