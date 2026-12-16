"""Compatibility and equality of triples of stationary cyclic cores.
All layer vertices are distinct *slots*. Repeated colours may be cloned first.
"""
from itertools import combinations_with_replacement as mult, combinations, permutations, product
from collections import Counter,defaultdict
B=range(3)
L=[tuple(range(3*j,3*j+3)) for j in B]
V=range(9)
def orient(i,j,relation,offset):
    U,W=L[i],L[j]
    # relation + means the cross rows follow U, - means W, 0 is cyclic
    step=1 if not relation else -1
    shift=-1 if relation==1 else 1
    return {(U[a],W[(offset+step*a+shift)%3]) for a in B}|{(W[(offset+step*a-shift)%3],U[a]) for a in B}
def basics(n):
    return {(L[i][a],L[i][(a+1)%3]) for i in range(n) for a in B}
def permitted(A,t):
    # No isolated vertex or out-fork inside the multiset t.
    return all((x,y) not in A or (x,z) not in A for x,y,z in permutations(t)) and all((x,y) in A or (x,z) in A or (y,x) in A or (z,x) in A for x,y,z in permutations(t))
def edges(A,n):
    return {t for t in mult(range(3*n),3) if len({i//3 for i in t})<=2 and permitted(A,t)}
def ok(E,n):
    return all(not all(t in E for t in combinations(s,3)) for s in mult(range(3*n),4))
def check_pairs():
    count=0
    f={(r,h):orient(0,1,r,h) for r,h in product((-1,0,1),B)}
    assert len(set(map(frozenset,f.values())))==9
    for p,q in product(permutations(B),repeat=2):
        C={(a,3+p[a]) for a in B}|{(3+a,q[a]) for a in B}
        if any((j,i) in C for i,j in C):continue
        A=basics(2)|C
        # The two core-pairs containing the predecessor and its successor
        # cannot extend. The two other pairs must extend.
        E={tuple(sorted((x,x,y))) for x,y in A}|set(L[:2])
        for i,j in [(0,1),(1,0)]:
            for x in L[j]:
                for y,z in combinations(L[i],2):
                    if any((a,b) in A and (a,x) in A for a,b in [(y,z),(z,y)]):continue
                    E.add(tuple(sorted((x,y,z))))
        if not ok(E,2):continue
        assert C in f.values() and E==edges(A,2)
        count+=1
    assert count==9
    return count
def predecessor(A,i,x):
    a=[v for v in L[i] if (v,x) in A]
    assert len(a)==1
    return a[0]
def explore(r,s,t,offset):
    A=basics(3)|orient(0,1,r,0)|orient(0,2,s,0)|orient(1,2,t,offset)
    E=edges(A,3)
    assert ok(E,3)
    xyz=list(product(*L))
    no={u for u in xyz if any((x,y) in A and (x,z) in A for x,y,z in permutations(u))}
    lines=[]
    for i in B:
        for x,y in product(L[(i+1)%3],L[(i+2)%3]):
            target=2-(predecessor(A,i,x)==predecessor(A,i,y))
            options=[]
            for zs in combinations(L[i],target):
                ts=frozenset(tuple(sorted((x,y,z))) for z in zs)
                if ts&no:continue
                if len(zs)==2 and all(tuple(sorted((*zs,b))) in E for b in (x,y)):continue
                options.append(ts)
            if not options:return []
            lines.append((frozenset(tuple(sorted((x,y,z))) for z in L[i]),options))
    pred=frozenset(q for q in xyz if permitted(A,q))
    answers=[]
    def visit(yes,rest,plan):
        if not plan:
            assert len(yes)==15 and len(rest)==12 and ok(E|yes,3)
            answers.append((yes,yes==pred))
            return
        tests=[]
        for line,opts in plan:
            choices=[z for z in opts if not z&rest and not ((line- z)&yes)]
            if not choices:return
            tests.append((line,choices))
        p=min(range(len(tests)),key=lambda j:len(tests[j][1]))
        line,choices=tests.pop(p)
        for z in choices:visit(yes|z,rest|(line-z),tests)
    visit(frozenset(),frozenset(),lines)
    return answers
def triplets(verbose=False):
    totals=Counter()
    for r,s,t,h in product((-1,0,1),(-1,0,1),(-1,0,1),B):
        z=explore(r,s,t,h)
        if z:
            if verbose:print(''.join('0+-'[j] for j in (r,s,t)),h,len(z),sum(p for _,p in z))
            totals[h,len(z),sum(p for _,p in z)]+=1
    return totals
if __name__=='__main__':
    print('pairs',check_pairs())
    print('triplets',dict(triplets(True)))
