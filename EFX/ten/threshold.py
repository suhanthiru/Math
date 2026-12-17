"""Exact sharpness checks for the partial-allocation guarantees.

No modules from the main proof are used. Every word is visited, including
empty bundles and the possibility of leaving any subset of the goods free.
"""
from itertools import product, permutations
from collections import Counter

N=tuple(range(4))
VALUES=(
    (4,0,0,0,2,0,3),
    (0,4,2,0,0,0,3),
    (4,0,2,1,0,0,0),
    (0,4,0,0,2,1,0),
)
X=(0,1,2,2,3,3,4)
Y=(0,1,2,2,3,2,3)

def require(c,msg):
    if not c:raise ValueError(msg)

def profile(m,generic):
    rows=tuple(row+(0,)*(m-7) for row in VALUES)
    if not generic:return rows
    return tuple(tuple((a<<m)+(1<<j) for j,a in enumerate(row)) for row in rows)

def direct(rows,w):
    m=len(w)
    val=[[0]*5 for _ in N]
    for g,j in enumerate(w):
        for i in N:val[i][j]+=rows[i][g]
    u=tuple(val[i][i] for i in N)
    if any(u[i]<val[i][j]-rows[i][g] for g,j in enumerate(w) if j<4 for i in N):
        return None
    return u

def check(generic):
    rows=profile(7,generic)
    base=direct(rows,X)
    complete=direct(rows,Y)
    require(base and complete,'one of the stated allocations fails')
    n=[0,0]
    best=[None,None]
    front=Counter()
    words=[[],[]]
    for w in product(range(5),repeat=7):
        u=direct(rows,w)
        if u is None:continue
        k=int(4 not in w)
        words[k].append(u)
        n[k]+=1
        if best[k] is None or u>best[k]:best[k]=u
        if k:
            reached=tuple(i for i in N if u[i]>=base[i])
            front[reached]+=1
    require(N not in front,'all four floors attained')
    orders=list(permutations(N))
    def value(u,order):return tuple(u[i] for i in order)
    def optimum(k,order):return max(value(u,order) for u in words[k])
    lost=[order for order in orders if optimum(1,order)<optimum(0,order)]
    for d in N:
        keep=tuple(i for i in N if i!=d)
        require(front[keep],'a three-agent floor missing')
    if not generic:
        require(base==(4,4,3,3) and best==[base,(4,4,3,2)] and complete==best[1],'lex bound')
        require(n==[2457,14],'strong EFX counts')
        require(N in lost,'no loss in the indicated order')
    else:
        require(not lost,'generic lex failure')
    print('Positive generic lift' if generic else 'Zero values')
    print('EFX counts, incomplete then complete',n)
    print('Initial and final utility vectors',base,complete)
    print('Lex optima',best,'orders losing utility',len(lost))
    print('Complete solutions by sets of met floors',dict(sorted(front.items())))

def padded():
    for m in [*range(7,55),82,130,257,513]:
        for g in [False,True]:
            rows=profile(m,g)
            u=direct(rows,X+(4,)*(m-7))
            v=direct(rows,Y+(2,)*(m-7))
            require(u and v and v[3]<u[3],(m,g,u,v))
    print('Padded witnesses verified on 52 sizes, before and after perturbation')

if __name__=='__main__':
    check(False)
    check(True)
    padded()
    print('PASS two full 5^7 enumerations')
