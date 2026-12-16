"""One new colour with arbitrary triples over an arbitrary cyclic refinement.
Use strict second variations to bound multiplicities before exact enumeration.
"""
from itertools import product,combinations,combinations_with_replacement as unordered
from collections import Counter
from fractions import Fraction as R
if not __debug__: raise RuntimeError("Run with assertions enabled")
parts=range(3)
def forms():
    # h outgoing-link hub, l a loop (= incoming to apex),
    # o outgoing from apex. Distinct slots unless h and o coincide.
    for H,L,O in product(range(2),repeat=3):
        for same in range(1+H*O):
            n=H+L+O-same
            yield n,0 if H else -1,H if L else -1,(-1 if not O else 0 if same else H+L)
def shapes(spec):
    pi=[];members=[];h=[];loop=set();out=set()
    for i,(n,a,b,c) in enumerate(spec):
        offset=len(pi)
        members.append(tuple(range(offset,n+offset)))
        h.append(a+offset if a>=0 else -1)
        if b>=0:loop.add(b+offset)
        if c>=0:out.add(c+offset)
        pi.extend([i]*n)
    if any(h[i]>=0 and not members[(i+1)%3] for i in parts):return
    for targets in product(*(range(1,1<<len(members[(i+1)%3])) if h[i]>=0 else [0] for i in parts)):
        B=set()
        for i in parts:
            for j,y in enumerate(members[(i+1)%3]):
                if targets[i]>>j&1:B.add((h[i],y))
        if any(x in out and y in out for x,y in B):continue
        if all((h[i],h[(i+1)%3]) in B for i in parts):continue
        yield pi,members,h,loop,out,B
def matrix(config):
    pi,groups,h,loops,out,B=config
    n=len(pi)
    return [[int((a in loops if a==b else pi[a]==pi[b] or (a,b) in B or (b,a) in B)) for b in range(n)] for a in range(n)]
def maximal(config,M):
    pi,groups,h,loops,out,B=config
    # A further arc from the apex or a further accepted apex triple would
    # strictly increase the objective. An incoming arc at a nonhub with neither
    # loop nor outgoing mark was already handled in the size reduction.
    if any(i not in loops|out and not any(row[j] for j in out) for i,row in enumerate(M)):return False
    for i,j in product(parts,repeat=2):
        if (i+1)%3!=j:continue
        for a,b in product(groups[i],groups[j]):
            if a in loops or (a,b) in B or (a in out and b in out):continue
            if any(M[c][b] and M[c][a] for c in (*groups[i],*groups[(j+1)%3])):continue
            return False
    return True
def strict(config,M):
    # Positive definiteness of -M on within-group redistributions.
    base=[(a,g[0]) for g in config[1] for a in g[1:]]
    Q=[[M[a][d]+M[b][c]-M[a][c]-M[b][d] for c,d in base] for a,b in base]
    while Q:
        p=Q[0][0]
        if p<=0:return False
        Q=[[p*Q[i][j]-r*Q[0][j] for j in range(1,len(Q))] for i,r in enumerate(row[0] for row in Q) if i]
    return True
def rank(config,M):
    pi,groups,h,loops,out,B=config
    n=len(pi)
    # Parameterize stationary mass vectors by one coordinate per nonempty
    # part and the apex. Only the within-part derivative equations are used.
    free=[g[0] for g in groups if g]+[n]
    piv=[a for g in groups for a in g[1:]]
    A=[[R(2*(M[a][v]-M[g[0]][v])) for v in range(n)]+[R(int(a in out)-int(g[0] in out))] for g in groups for a in g[1:]]
    for row in A:
        for g in groups:
            for a in g[1:]:row[a]-=row[g[0]]
    for i,v in enumerate(piv):
        s=next(j for j in range(i,len(A)) if A[j][v])
        A[s],A[i]=A[i],A[s]
        A[i]=[x/A[i][v] for x in A[i]]
        for j,row in enumerate(A):
            if i!=j and row[v]:A[j]=[a-row[v]*b for a,b in zip(row,A[i])]
    X=[[R(u==v) if u in free else -A[piv.index(u)][v] for v in free] for u in range(n+1)]
    for g in groups:
        for a in g[1:]:X[g[0]]=[v-w for v,w in zip(X[g[0]],X[a])]
    return X
def feasible(A):
    # Exact strict Fourier-Motzkin. A x > 0 in at most 4 coordinates.
    A={tuple(row) for row in A}
    while A and len(next(iter(A))):
        P=[r for r in A if r[0]>0];N=[r for r in A if r[0]<0]
        A={r[1:] for r in A if not r[0]}|{tuple(x/n[0]*(-1)+y/p[0] for x,y in zip(n[1:],p[1:])) for p in P for n in N}
    return not A
def tensor(config,M):
    pi,groups,h,loops,out,B=config
    n=len(pi);V=range(n+1)
    def edge(x,y,z):
        if y==n:return int(x in out)
        if z==n:return M[x][y]
        s=[pi[v] for v in (x,y,z)]
        return int(len(set(s))==3 or any(s.count(i)==2 and (i+1)%3 in s for i in parts))
    T={v:edge(*sorted(v)) for v in product(V,repeat=3)}
    assert not any(all(T[t] for t in combinations(s,3)) for s in unordered(V,4))
    return T
def enumerate_apex(minimum=7):
    counts=Counter()
    for spec in product(forms(), repeat=3):
        n=1+sum(g[0] for g in spec)
        if n<minimum or min(spec[k:]+spec[:k] for k in parts)!=spec:continue
        for config in shapes(spec):
            counts[n,'raw']+=1
            M=matrix(config)
            if not maximal(config,M):continue
            counts[n,'maximal']+=1
            if not strict(config,M):continue
            counts[n,'strict']+=1
            A=rank(config,M)
            if not feasible(A):continue
            counts[n,'stationary']+=1
            yield config,A,tensor(config,M)
    print(sorted(counts.items()))
if __name__=='__main__':
    for ix,(c,A,T) in enumerate(enumerate_apex()):
        if ix<10:print('case',ix,c[0],c[2:],flush=True)
