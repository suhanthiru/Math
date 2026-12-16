import sys,time,itertools
sys.path.insert(0,'../.solver')
from pysat.solvers import Solver
squares={i*i%17 for i in range(1,17)}
def choices(n,c,k):
    return [s for s in itertools.combinations(range(n),k) if all(((a-b)%17 in squares)==c for a,b in itertools.combinations(s,2))]
def genlists(n):
    return {(c,k):choices(n,c,k) for c in (0,1) for k in (1,2,3)}
def cl(a,b,cross,anchors):
    # Blue represented by 1 (squares in P).
    clauses=[]
    left,right=genlists(a),genlists(b)
    for c in (0,1):
        for root in [None,*anchors]:
            k=5 if root is None else 4
            for i in range(max(1,k-3),min(4,k)):
                l=left[c,i]
                r=right[c,k-i]
                if root is not None:
                    l=[m for m in l if all((root[0]>>x&1)==c for x in m)]
                    r=[m for m in r if all((root[1]>>x&1)==c for x in m)]
                for L in l:
                    for R in r:
                        clauses.append([(1-2*c)*(i*b+k+1) for i in L for k in R])
    return clauses
def run(a,b,anchors,cap):
    cs=cl(a,b,0,anchors)
    st=time.time()
    with Solver(name='cadical195',bootstrap_with=cs) as s:
        s.conf_budget(cap)
        ok=s.solve_limited()
        print(a,b,anchors,len(cs),ok,s.accum_stats()['conflicts'],round(time.time()-st,3),flush=True)
        if ok:print(''.join('1' if i>0 else '0' for i in s.get_model()),flush=True)
qs=[sum(1<<i for i in x) for x in itertools.combinations(range(17),8) if not any(set(t).issubset(x) for t in choices(17,1,3))]
if __name__=='__main__':
    print(qs,flush=True)
    run(17,17,[(qs[0],qs[0])],300000)
    run(17,17,[],500000)
    run(17,17,[(qs[0],qs[-1])],300000)
    run(17,16,[(qs[0],next(q for q in qs if q<65536))],300000)
