"""Projection to the two private sets plus two red-adjacent blue agreements."""
from one import genlists, Solver
import os,sys,itertools,time,random
from concurrent.futures import ProcessPoolExecutor

G=genlists(17)
M=(1<<17)-1
def crosses(c,k,x=M,y=M):
    for i in range(max(1,k-3),min(k,4)):
        A=[r for r in G[c,i] if all((x>>j)&1 for j in r)]
        B=[r for r in G[c,k-i] if all((y>>j)&1 for j in r)]
        for a,b in itertools.product(A,B):
            yield [(1-2*c)*(17*j+l+1) for j in a for l in b]

BASE=list(crosses(0,5))+list(crosses(1,5))
def build(a,b,full,blue=False):
    x,y=[M^p for p in a[:2]]
    r,s=[M^p for p in b[:2]]
    lead=list(crosses(0,3,x&y,r&s))+list(crosses(0,4,x,r))+list(crosses(0,4,y,s))
    if blue: lead+=list(crosses(1,4,M^x,M^r))+list(crosses(1,4,M^y,M^s))
    if full: return lead+BASE
    select=lambda q: bool(((x|y)>>((q-1)//17)&1) and ((r|s)>>((q-1)%17)&1))
    return lead+[c for c in BASE if all(select(abs(z)) for z in c)]

def attempt(t):
    i,j,a,b,budget,solver,full=t
    clauses=build(a,b,full)
    st=time.perf_counter()
    with Solver(name=solver,bootstrap_with=clauses) as s:
        s.conf_budget(budget)
        sat=s.solve_limited()
        result=[i,j,solver,a[-1],b[-1],len(clauses),sat,s.accum_stats()['conflicts'],round(time.perf_counter()-st,2)]
        if sat:
            code=''.join('1' if j>0 else '0' for j in s.get_model()[:289]);result.append(code)
            assert all(any((code[abs(v)-1]=='1')==(v>0) for v in c) for c in clauses)
        print(*result,flush=True)
        return result
if __name__=='__main__':
    rows=[tuple(map(int,l.split())) for l in open('pairs.txt')]
    pairs=list(itertools.combinations_with_replacement(range(len(rows)),2))
    random.Random(101).shuffle(pairs)
    cap=int(sys.argv[1]);workers=int(sys.argv[2]);solver=sys.argv[3];sel=int(sys.argv[4]);full=int(sys.argv[5])
    pairs=[(0,0),(0,1),(1,1),(2,2),(4,4),*pairs[:sel]]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for r in pool.map(attempt,[(i,j,rows[i],rows[j],cap,solver,full) for i,j in pairs]):pass
