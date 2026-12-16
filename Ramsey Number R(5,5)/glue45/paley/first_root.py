"""Tests for a red-anchored crossing of two P17 graphs."""
from one import cl, Solver
import time,os,itertools,sys
from concurrent.futures import ProcessPoolExecutor
def attempt(t):
    a,b,budget,solver=t
    # Blue is True. Retain red K4 restrictions only for the added vertex.
    clauses=[c for c in cl(17,17,0,[(a,b)]) if len(c)==6 or c[0]>0]
    st=time.time()
    with Solver(name=solver,bootstrap_with=clauses) as s:
        s.conf_budget(budget)
        sat=s.solve_limited()
        result=[a,b,solver,len(clauses),sat,s.accum_stats()['conflicts'],int(time.time()-st)]
        if sat:
            code=''.join('1' if j>0 else '0' for j in s.get_model()[:289]);result.append(code)
            assert all(any((code[abs(v)-1]=='1')==(v>0) for v in c) for c in clauses)
        print(*result,flush=True)
        return result
if __name__=='__main__':
    q=[11683,13515,1243,3251,4717]
    pairs=list(itertools.combinations_with_replacement(q,2))
    cap=int(sys.argv[1]);workers=int(sys.argv[2])
    solver=sys.argv[3]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for r in pool.map(attempt,[(a,b,cap,solver) for a,b in pairs]):pass
