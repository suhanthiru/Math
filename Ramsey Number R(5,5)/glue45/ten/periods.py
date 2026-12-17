"""Derive the remaining ten-square row supports from the two quadratic forms.
All enumeration is over labelled objects except for explicit relabellings below.
"""
from itertools import combinations, permutations, product
from collections import defaultdict
from pathlib import Path
from functools import lru_cache

def need(ok,reason):
    if not ok:raise ArithmeticError(reason)
def vectors(n,d):
    if d>=0:
        for group in combinations(range(n),d):yield sum(1<<i for i in group)
def hgraphs(k):
    # k high-degree groups of each sign. Each induced graph has even degrees.
    inner=[]
    for m in range(1<<(k*(k-1)//2)):
        a=[0]*k
        for bit,(i,j) in enumerate(combinations(range(k),2)):
            if m>>bit&1:a[i]|=1<<j;a[j]|=1<<i
        if all(bin(x).count('1')%2==0 for x in a):inner.append(a)
    for a,b in product(inner,repeat=2):
        r=[5-x.bit_count() for x in a]
        c=[5-x.bit_count() for x in b]
        if sum(r)!=sum(c) or max(r+c)>k:continue
        rows=[];cols=[0]*k
        def visit(j):
            if j==k:
                g=[x+(y<<k) for x,y in zip(a,rows)]+[y+(x<<k) for x,y in zip(b,cols)]
                if all(((g[i]&g[j]).bit_count()&1)==(int(i//k==j//k)&(g[i]>>j))
                       for i,j in combinations(range(2*k),2)):
                    yield tuple(g)
                return
            for mask in vectors(k,r[j]):
                if any(not 0<=c[t]-((mask>>t)&1)<=k-1-j for t in range(k)):continue
                if any((((a[j]&a[t]).bit_count()+(mask&rows[t]).bit_count())&1)!=((a[j]>>t)&1)
                       for t in range(j)):continue
                rows.append(mask)
                for t in range(k):
                    if mask>>t&1:cols[t]|=1<<j;c[t]-=1
                yield from visit(j+1)
                for t in range(k):
                    if mask>>t&1:cols[t]^=1<<j;c[t]+=1
                rows.pop()
        yield from visit(0)

def check_single():
    for k in (3,4,5):
        found=set(hgraphs(k));print('single degree-five part',2*k,'sign-labelled',len(found))
        target=set()
        if k==5:
            F=31
            for p in permutations(range(k)):
                inv=[p.index(i) for i in range(5)]
                target.add(tuple([F^(1<<i)^(1<<(5+p[i])) for i in range(5)]+
                                 [(F<<5)^(1<<(i+5))^(1<<inv[i]) for i in range(5)]))
        need(found==target,'unresolved single graph')

def matrix(rows):return tuple(map(tuple,rows))
def transpose(x):return matrix(zip(*x))
def mult(x,y):
    cols=transpose(y)
    return matrix([sum(a*b for a,b in zip(r,c)) for c in cols] for r in x)

N=range(5)
D=tuple(combinations(N,2))
perms=list(permutations(N))
derange=[p for p in perms if not any(i==p[i] for i in N)]
def switch(signs):
    # Precompute all signed copies of K5 by the Gram matrix required of C.
    table=defaultdict(list)
    for vector in product((1,-1),repeat=10):
        a=[[0]*5 for _ in N]
        for v,(i,j) in zip(vector,D):a[i][j]=a[j][i]=v
        if signs and a[0][1:]!=[1]*4:continue
        square=mult(a,a)
        table[tuple(-square[i][j]-a[i][j] for i,j in D)].append(matrix(a))
    return table

def possible(M,library):
    # Only off-diagonal entries are needed. The completed matrix is tested again.
    t=mult(M,transpose(M))
    return library.get(tuple(t[i][j] for i,j in D),())

def assemble(a,b,c):
    rows=[]
    for i in N:
        rows.append([int(i==j)+2*a[i][j] for j in N]+[2*x for x in c[i]])
    for i in N:
        rows.append([2*c[j][i] for j in N]+[-int(i==j)-2*b[i][j] for j in N])
    return matrix(rows)
def relabel(board,p):
    return tuple(sorted((p[i],p[j]) for i,j in board))
def least(board):
    return min(relabel(board,p) for p in perms)
def diagrams():
    # Ties are transferred simultaneously on the two K5s.
    unique=set()
    for a,b in combinations(derange,2):
        if any(x==y for x,y in zip(a,b)):continue
        edges=tuple(sorted((i,p[i]) for i in N for p in (a,b)))
        unique.add(least(edges))
    return sorted(unique)

plus,minus=switch(True),switch(False)
@lru_cache(None)
def forms(board):
    val=53 if len(board)==10 else 37
    out=[]
    for sign in product((-2,2),repeat=len(board)):
        c=[[int(i==j) for j in N] for i in N]
        for (i,j),v in zip(board,sign):c[i][j]=v
        left=possible(c,plus)
        if not left:continue
        right=possible(transpose(c),minus)
        for a,b in product(left,right):
            h=assemble(a,b,c)
            if mult(h,h)==matrix([val*(i==j) for j in range(10)] for i in range(10)):out.append(h)
    return tuple(out)

def support(p,q):
    rows=[]
    for i in range(20):
        mask=0
        for j in range(20):
            if i==j:continue
            r=p[i//2][j//2]+(-1 if (i+j)%2 else 1)*q[i//2][j//2]
            need(abs(r) in (0,4),'unexpected off-diagonal entry')
            if r==0:mask|=1<<j
        need(mask.bit_count()==8,'uniform degree')
        rows.append(mask)
    return tuple(rows)
def generate():
    check_single()
    seen=set()
    boards=diagrams()
    print('two-regular bipartite support orbits',len(boards))
    for board in boards:
        pp=forms(board)
        if not pp:continue
        print('positive form support',board,'forms',len(pp))
        for z in derange:
            col=tuple(enumerate(z))
            if set(board)&set(col):continue
            qq=forms(col)
            print('negative form support',z,'forms',len(qq))
            for p,q in product(pp,qq):seen.add(support(p,q))
    need(len(seen)==2,'unexpected inventory')
    return seen
if __name__=='__main__':
    found=generate()
    for g in sorted(found):print(*g)
    print('VERIFIED',len(found),'ten-square supports')
