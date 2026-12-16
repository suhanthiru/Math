"""Check the signed-block obstructions that force synchronization by run.
This version directly loops over pairs of internal graphs and the 512
cross masks. No imports from another project file or generated input.
"""
from itertools import combinations as two,combinations_with_replacement as rep, product
from collections import Counter
from functools import cache
def test(s):
    n=len(s)
    D=[list(range(3*i,3*i+3)) for i in range(n)]
    arcs={(a,b) for a,b in product(range(3*n),repeat=2) if (b-a)%3==s[min(a,b)//3]%3}
    faces=set()
    for a,b,c in rep(range(3*n),3):
        if a%3==b%3==c%3:continue
        if any((i,j) in arcs and (i,k) in arcs for i,j,k in ((a,b,c),(b,a,c),(c,a,b))):continue
        faces.add((a,b,c))
    def ok(S):return all((a,b) not in S or (a,c) not in S or (b,c) not in S for a,b,c in faces)
    diag=[]
    for A in D:
        out=[]
        for k in range(7):
            for H in two(rep(A,2),k):
                t=sum(a==b for a,b in H)-1
                if t in (-1,0,1) and 2*k-t-1==5-t*t and ok(H):out.append((t,frozenset(H)))
        diag.append(out)
    @cache
    def blocks(i,j,H,K):
        t,U=H;u,V=K
        return [frozenset(F) for F in two(product(D[i],D[j]),5-t*u) if ok(U|V|frozenset(F))]
    tally=Counter()
    for h in product(*diag):
        t=tuple(a[0] for a in h)
        if min(t)!=-1 or max(t)!=1:continue
        for W in product(*(blocks(i,j,h[i],h[j]) for i,j in two(range(n),2))):
            if ok(frozenset().union(*W)):tally[t]+=1
    print('word',s,sorted(tally.items()),flush=True)
    assert all(not (u[0]==1 and u[-1]==-1) for u in tally)
    return tally
if __name__=='__main__':
    for a in (1,-1):
        assert test((a,-a))=={(-1,1):3}
        assert test((a,-a,a))=={(-1,-1,1):3,(-1,0,1):3,(-1,1,0):3}
