"""Three red agreements in a triangle. Only red contacts outside the maximal
sets are assumed. Remove the blue contact clauses unless contacts are exact."""
from twored import crosses,BASE,M,Solver
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from functools import lru_cache
import random,sys,time
def clauses(a,b,g,a_exact):
    x=[M^i for i in a]
    y=[M^i for i in b]
    yield from BASE
    for k in (1,2,3):
        for z in combinations(range(3),k):
            A=B=M
            for i in z:A&=x[i];B&=y[i]
            yield from crosses(0,5-k,A,B)
    if a_exact:
        for i,j in zip(a,b):
            yield from crosses(1,4,i,j)
def solve(arg):
    i,j,a,b,budget,solver,exact,mode=arg
    cs=list(clauses(a,b,0,exact))
    best=2
    st=time.perf_counter()
    outcomes=[]
    for w in (sorted(range(3),key=lambda v:a[v].bit_count()+b[v].bit_count()) if mode=='local' else [3]):
        if w==3:f=cs
        else:
            A=M^a[w];B=M^b[w]
            good=[False]+[(A>>x&1) and (B>>y&1) for x in range(17) for y in range(17)]
            f=[c for c in cs if all(good[abs(v)] for v in c)]
        with Solver(name=solver,bootstrap_with=f) as s:
            s.conf_budget(budget)
            sat=s.solve_limited()
            side=(34-a[w].bit_count()-b[w].bit_count()) if w<3 else 34
            status='?' if sat is None else '+' if sat else '-'
            best=min(best,2 if sat is None else int(sat))
            outcomes.append(f"{side}{status}{s.accum_stats()['conflicts']}")
            if sat is False:break
    return [i,j,sum(x.bit_count() for x in a+b),best,*outcomes,round(time.perf_counter()-st,3)]
def run(budget,workers,solver,exact,mode,count):
    rows=[];canon=[]
    for line in open('all_triangles.txt' if exact else 'triangles.txt'):
        a,b,c,d,h=map(int,line.split())
        if h:canon.append(len(rows))
        rows.append(((a,b,c),d.bit_count()))
    print('representatives',len(canon),'ordered',len(rows),flush=True)
    rng=random.Random(1231)
    tasks=[]
    for _ in range(count):
        while True:
            i,j=rng.choice(canon),rng.randrange(len(rows))
            (a,g),(b,h)=rows[i],rows[j]
            if g+h>4:continue
            if min(x.bit_count()+y.bit_count() for x,y in zip(a,b))<12:continue
            break
        tasks.append((i,j,a,b,budget,solver,exact,mode))
    answers=[0,0,0]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for res in pool.map(solve,tasks):
            print(*res,flush=True)
            answers[res[3]]+=1
    print('results unsat sat timeout',answers)
if __name__=='__main__':
    run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),sys.argv[5],int(sys.argv[6]))
